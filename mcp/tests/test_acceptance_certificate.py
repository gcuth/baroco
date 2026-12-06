"""The certificate file of a document: Lean accepts the file that the executable writes.

The golden cases of `certify` do not hold the text of the file, because the
oracle does not write Lean text. These tests are the check of this text. They
make a version of a document in a workspace with the tools of the server,
ask the executable for the certificate file, write it to the workspace and
run Lean on it in the project of the library.

A file that Lean accepts has literals that Lean reads with their types, and
each `#guard` line of the file holds: the literal is the data of its file of
the workspace. After a change of one of these files, Lean does not accept
the certificate. Each theorem of the file is true: the kernel of Lean
evaluated its check, and the result is the result of the statement. Lean
prints the axioms of each proof, and they are permitted axioms.

One text has the marks that end a comment and a string of Lean in the source
and in the reading. A text of a client is data of the file, not Lean code
(the specification, section 11.6).
"""

import json
from pathlib import Path
from typing import Any

import anyio
import pytest
from mcp import Client
from mcp.types import TextContent

from baroco_mcp import procs, prover, server, store
from tests import oracle
from tests.golden import MADE, request_text
from tests.helpers import BINARY, NO_CHECKER, PROFILES, REPO, long_draft, settings

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

FIELD = MADE["certify"]
"""The field of a response of `certify` that holds the text of the file."""

WORKED: Json = oracle.WORKED_READING | {
    "units": oracle.WORKED_MAP_UNITS,
    "map": oracle.WORKED_MAP,
    "forms": oracle.WORKED_FORMS,
}
"""The reading of the reader `b1` of the worked example, with its map and its forms."""

PARAGRAPHS = 28
"""The number of paragraphs of the long text of the performance test: more than 2,000
words."""

LIMIT = 600.0
"""The number of seconds that Lean has for the certificate of a text of 2,000 words (the
specification, section 18)."""

ROUNDS = 3000
"""The largest number of times that a test asks for the state of a job: 10 minutes."""

PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
"""The axioms that a proof of a certificate file can use."""

PROFILE_NAMES = ("layperson", "sceptic", "specialist")
"""The names of the profiles of the repository."""

THEOREMS = (
    "cover_ok",
    "syntax_wf",
    "doc_is",
    "obligations_are",
    "reading_wf",
    "reading_scope",
    "open_obligations",
    "style_idle",
    "audit_clarity",
    "style_tropes",
    "style_format",
    "style_estimative",
    "style_scholarly",
)
"""The names of the theorems of a certificate file for a version with no syntax annotation
of each paragraph, in the order of the file. Such a version has no theorem for the pack
`clarity`."""

STEPS = (
    "step_s1_forms",
    "step_s1_invalid",
    "alt_s1_1_forms",
    "alt_s1_1_valid",
    "step_s2_forms",
    "step_s2_valid",
)
"""The names of the theorems about the steps of the worked example, after the checks of tier
T4: the forms and the verdict of each step, and of the first step with the live alternative
of the form of its premise."""

ARGUMENT = (
    "labels",
    "labels_questions",
    "trace_layperson",
    "trace_sceptic",
    "trace_specialist",
)
"""The names of the theorems about the argument of the worked example: the labels of its
steps, and the findings of tier T3 for each profile of the repository."""

MARKS = 'The note said "stop -/ here" and \\ then, naïvely, it ended.\n'
"""A text with the marks that end a comment and a string of Lean."""

LABEL = 'the "note" -/ of the café \\'
"""A text of a reading with the same marks."""


async def version(  # noqa: PLR0913 - the layers of a version
    workspace: Path,
    text: str,
    reading: Json,
    rows: dict[str, str] | None = None,
    *,
    checked: bool = False,
    profiles: Path = PROFILES,
) -> tuple[server.Settings, str]:
    """Make a version of a document with a reading, and with the annotations `rows`.

    `rows` has the CoNLL-U text of the reader `s1` for some paragraphs. With
    `checked`, the server runs the checks of tier T4 on the reading, so the
    workspace has the run of each proof file. `profiles` is the directory of
    the profiles. The result is the settings of the server and the handle of
    the version.
    """
    chosen = settings(BINARY, workspace, profiles=profiles)
    async with Client(server.build_server(chosen)) as client:
        opened = await client.call_tool("doc_open", {"text": text})
        handle = str(opened.structured_content["doc"])
        for para, conllu in (rows or {}).items():
            asked = {"doc": handle, "para": para, "reader": "s1", "conllu": conllu}
            assert (await client.call_tool("syntax_put", asked)).structured_content["accepted"]
        put = await client.call_tool("reading_put", {"doc": handle, **reading})
        if checked:
            tier: Json = {"doc": handle, "reader": reading["reader"]["id"], "tiers": ["T4"]}
            await client.call_tool("check", tier)
    assert put.structured_content["accepted"]
    return chosen, handle


async def certificate(chosen: server.Settings, handle: str, reader: str = "b1") -> Path:
    """Write the certificate file of a version for a reader, and return its path."""
    request = server.certificate_request(chosen, handle, reader)
    response = await server.ask(chosen.binary, "certify", request)
    return server.save_certificate(chosen, request, response)


async def lean(path: Path) -> procs.Result:
    """Run Lean on a certificate file in the project of the library."""
    return await procs.run([*prover.COMMAND, str(path)], stdin="", cwd=REPO)


def assert_certified(result: procs.Result, path: Path) -> None:
    """Check that Lean accepted a certificate file, and each proof has permitted axioms only.

    Lean prints one line for each theorem of the file, and no other line: the
    axioms of the proof of the theorem, or that the proof has no axiom.
    """
    text = path.read_text(encoding="utf-8")
    names = [line.split()[1] for line in text.splitlines() if line.startswith("theorem ")]
    printed = prover.printed_axioms(result.stdout)
    assert result.stderr == ""
    assert result.returncode == 0
    assert sorted(printed) == sorted(f"Certificate.{name}" for name in names)
    assert len(printed) == len(names)
    assert len(result.stdout.splitlines()) == len(names)
    assert all(set(axioms) <= PERMITTED for axioms in printed.values())
    assert text.count("\n#print axioms ") == len(names)


async def test_the_tools_certify_appendix_c_from_the_text_to_the_certificate(
    tmp_path: Path,
) -> None:
    """The acceptance of milestone M6: the certificate of appendix C builds.

    The tools go the whole way with Lean: they open the text, take the
    reading, run the checks of tier T4, write the certificate file and run
    Lean on it as a job. The certificate lists permitted axioms only (the
    specification, section 18). Then the kernel checker of the toolchain
    replays the file with each module that it imports.
    """
    chosen = settings(BINARY, tmp_path, checker=prover.CHECKER)
    async with Client(server.build_server(chosen)) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = str(opened.structured_content["doc"])
        await client.call_tool("reading_put", {"doc": handle, **WORKED})
        await client.call_tool("check", {"doc": handle, "reader": "b1", "tiers": ["T4"]})
        started = await client.call_tool("certify", {"doc": handle, "reader": "b1"})
        job = str(started.structured_content["job"])
        state = await client.call_tool("job", {"job": job})
        for _ in range(ROUNDS):
            if state.structured_content["status"] != "running":
                break
            await anyio.sleep(0.2)
            state = await client.call_tool("job", {"job": job})

    assert started.structured_content["omitted"] == []
    content = state.structured_content
    assert content["status"] == "certified"
    certificate = content["certificate"]
    directory = store.version_dir(tmp_path, handle) / "cert"
    assert json.loads((directory / "certificate.json").read_text(encoding="utf-8")) == certificate
    assert set(certificate["axioms"]) <= PERMITTED
    assert certificate["replay"] == "passed"
    assert [item["name"] for item in certificate["theorems"]] == [*THEOREMS, *STEPS, *ARGUMENT]
    assert {item["status"] for item in certificate["theorems"]} == {"proved"}
    assert all(set(item["axioms"]) <= PERMITTED for item in certificate["theorems"])
    assert certificate["hashes"]["source"] == oracle.sha(oracle.WORKED_EXAMPLE + "\n")
    (block,) = state.content
    assert isinstance(block, TextContent)
    assert f"For source {certificate['hashes']['source'][:12]}, reading b1@" in block.text
    assert "- step_s1_invalid: The step s1 is not valid: " in block.text
    assert "- step_s2_valid: The step s2 is valid: Lean checks a proof" in block.text


async def test_lean_accepts_the_certificate_of_the_worked_example(tmp_path: Path) -> None:
    """Lean reads each literal with its type, and each literal is the data of its file.

    This is the certificate of appendix C of the specification. The server
    ran the checks of tier T4 before, so the second step has its proof: the
    file has the three theorems of the sketch of the appendix.
    """
    chosen, handle = await version(tmp_path, oracle.WORKED_EXAMPLE + "\n", WORKED, checked=True)

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    for name in oracle.LITERALS:
        assert text.count(f"\ndef {name} : ") == 1
    assert text.count("\n#guard ") == len(oracle.TIES) + len(PROFILE_NAMES)
    for name in PROFILE_NAMES:
        assert text.count(f"\ndef profile_{name} : Baroco.State.Profile :=\n") == 1
    assert [line.split()[1] for line in text.splitlines() if line.startswith("theorem ")] == [
        *THEOREMS,
        *STEPS,
        *ARGUMENT,
    ]
    # The verdicts of the steps are the data of the last theorems: the logic refutes the
    # first step, so the two steps are out, and the thesis is not established.
    assert '{ verdicts := { valid := ["s2"], invalid := ["s1"] }, clash := none }' in text
    assert text.count("Baroco.Arg.Label.out") == 2 * 2
    assert 'profile_sceptic reading proved = [("READ-CLAIM-BARE", ' in text
    assert "Baroco.Oblig.openIds reading obligations.obligations = [] :=" in text
    # The first step is not valid: a model refutes it. It is valid with the live alternative
    # of its premise, by its truth table. The second step is valid by the tactic set.
    assert "\n  Baroco.Logic.countermodel_refutes { n := 1, " in text
    assert text.count("\n  Baroco.Logic.propValid_sound (by decide +kernel)\n") == 1
    assert text.count("\n  by baroco_fo\n") == 1


async def test_lean_accepts_a_certificate_with_commitments_that_the_logic_refutes(
    tmp_path: Path,
) -> None:
    """The file proves that the commitments of the author are inconsistent, and reads a profile.

    The second premise of the second step denies the first one, so the step
    is valid for a trivial reason. The directory of the profiles has one
    profile, and its name has a hyphen: the names with it are in the
    quotation marks of Lean.
    """
    words = oracle.WORKED_FORMS["props"]["P2"]["lex"]
    denied = {"form": "~(ex c. all e. Event(e) -> Causes(c, e))", "lex": words[:2]}
    forms: Json = oracle.WORKED_FORMS | {"props": oracle.WORKED_FORMS["props"] | {"P2": denied}}
    profiles = tmp_path / "profiles"
    profiles.mkdir()
    profile = json.loads((PROFILES / "sceptic.json").read_text(encoding="utf-8"))
    (profiles / "my-reader.json").write_text(
        json.dumps(profile | {"name": "my-reader"}), encoding="utf-8"
    )
    chosen, handle = await version(
        tmp_path / "workspace",
        oracle.WORKED_EXAMPLE + "\n",
        WORKED | {"forms": forms},
        profiles=profiles,
    )

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    assert "\ntheorem commitments_forms :\n" in text
    assert "\ntheorem commitments_clash :\n" in text
    assert (
        "\n  Baroco.Logic.Entails.of_fls (Baroco.Logic.propValid_sound (by decide +kernel))" in text
    )
    assert 'clash := some { claims := [("P1", true), ' in text
    assert "\ndef «profile_my-reader» : Baroco.State.Profile :=\n" in text
    assert "\ntheorem «trace_my-reader» :\n" in text
    assert '("READ-COMMIT-CLASH", Baroco.Report.Severity.error, ' in text


async def test_lean_accepts_the_theorems_of_modal_steps(tmp_path: Path) -> None:
    """The file states each modal step as a modal entailment, and Lean accepts each proof.

    The reading has four modal steps. The first one is valid by a proof of the
    tactic set for the frame condition `S5`, the second one by the truth
    table, and the fourth one for a trivial reason: its premise has no Kripke
    model for `S5`. The third one is not valid: its theorem has a Kripke model
    in its proof. Each proof goes through the theorem that a proof of the
    first-order step is a proof of the modal step.
    """

    def form(text: str) -> Json:
        letters = [name for name in oracle.LETTERS if name in text]
        return {"form": text, "lex": [{"sym": name, "implicit": True} for name in letters]}

    steps = [
        *oracle.WORKED_MAP["steps"],
        oracle.unmarked_step("s3", ["C2"], "P1"),
        oracle.unmarked_step("s4", ["D1"], "C2"),
    ]
    props = oracle.WORKED_MAP["props"] | {
        "D1": {"gloss": "The author knows a thing that is not so.", "kind": "claim"}
    }
    reading: Json = WORKED | {
        "map": oracle.WORKED_MAP | {"props": props, "steps": steps},
        "forms": {
            "sig": {"preds": oracle.LETTERS, "modals": oracle.MODALS},
            "props": {
                "P1": form("box Rain"),
                "C1": form("Rain"),
                "P2": form("box[may] Rain"),
                "C2": form("box[may] Rain | Wet"),
                "D1": form("box Rain & ~Rain"),
            },
        },
    }
    chosen, handle = await version(tmp_path, oracle.WORKED_EXAMPLE + "\n", reading, checked=True)

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    names = [line.split()[1] for line in text.splitlines() if line.startswith("theorem step_")]
    assert names == [
        "step_s1_forms",
        "step_s1_frames",
        "step_s1_valid",
        "step_s2_forms",
        "step_s2_frames",
        "step_s2_valid",
        "step_s3_forms",
        "step_s3_frames",
        "step_s3_invalid",
        "step_s4_forms",
        "step_s4_frames",
        "step_s4_valid",
    ]
    lifted = "\n  Baroco.Logic.modalEntails_of_entails (base := 2) (here := 0) "
    assert text.count(lifted + "(by show Baroco.Logic.Entails [") == 1
    assert text.count(lifted + "(Baroco.Logic.propValid_sound (by decide +kernel))") == 1
    assert text.count(lifted + "(Baroco.Logic.Entails.of_fls (by show ") == 1
    assert "\n  Baroco.Logic.countermodel_refutes_modal (base := 2) (here := 0) { n := " in text
    assert (
        "\n    Baroco.Logic.ModalEntails [Baroco.Logic.Frame.s5, Baroco.Logic.Frame.k] "
        "[Baroco.Logic.Form.box 0 (Baroco.Logic.Form.atom 0 [])] (Baroco.Logic.Form.atom 0 [])"
    ) in text


async def test_lean_accepts_a_clash_of_commitments_with_modal_forms(tmp_path: Path) -> None:
    """The file proves that commitments with modal forms have no Kripke model.

    The author knows that it rains, and for all that the author knows it does
    not rain. For the frame condition `S5`, a proof of the tactic set shows
    the clash. The theorem states a modal entailment, and a theorem before it
    states the frame conditions.
    """
    texts = {"P1": "box Rain", "C1": "Wet", "P2": "dia ~Rain", "C2": "Wet"}
    forms: Json = {
        "sig": {"preds": oracle.LETTERS, "modals": oracle.MODALS},
        "props": {
            prop: {
                "form": text,
                "lex": [{"sym": name, "implicit": True} for name in oracle.LETTERS if name in text],
            }
            for prop, text in texts.items()
        },
    }
    chosen, handle = await version(
        tmp_path, oracle.WORKED_EXAMPLE + "\n", WORKED | {"forms": forms}, checked=True
    )

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    assert "\ntheorem commitments_frames :\n" in text
    assert (
        "\ntheorem commitments_clash :\n    Baroco.Logic.ModalEntails [Baroco.Logic.Frame.s5, "
        "Baroco.Logic.Frame.k] ["
    ) in text
    assert (
        "\n  Baroco.Logic.modalEntails_of_entails (base := 2) (here := 0) "
        "(by show Baroco.Logic.Entails ["
    ) in text
    assert 'how := "script", frames := [("know", "S5")] }' in text


async def test_a_step_with_no_run_of_its_proof_file_has_no_theorem(tmp_path: Path) -> None:
    """Without the checks of tier T4 before, the second step has no verdict and no theorem."""
    chosen, handle = await version(tmp_path, oracle.WORKED_EXAMPLE + "\n", WORKED)

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    assert "\ntheorem step_s2_forms :" in text
    assert "\ntheorem step_s2_valid :" not in text
    assert "baroco_fo" not in text


async def test_lean_accepts_a_certificate_that_states_open_obligations(tmp_path: Path) -> None:
    """A theorem states the result of its check as it is: a list of open obligations."""
    reading: Json = {"reader": oracle.B1, "units": oracle.WORKED_UNITS[:2]}
    chosen, handle = await version(tmp_path, oracle.WORKED_EXAMPLE + "\n", reading)

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    assert 'Baroco.Oblig.openIds reading obligations.obligations = ["O:p01:' in text


async def test_lean_rejects_a_theorem_with_another_result(tmp_path: Path) -> None:
    """A statement with a result that is not the result of the check is no theorem."""
    reading: Json = {"reader": oracle.B1, "units": oracle.WORKED_UNITS[:2]}
    chosen, handle = await version(tmp_path, oracle.WORKED_EXAMPLE + "\n", reading)
    path = await certificate(chosen, handle)
    text = path.read_text(encoding="utf-8")
    start = text.index("Baroco.Oblig.openIds reading obligations.obligations = [")
    stop = text.index("] :=\n", start)
    path.write_text(text[:start] + text[start:stop].split(" = [")[0] + " = [" + text[stop:])

    result = await lean(path)

    # Lean does not accept the proof: the theorem has the axiom of a proof with a fault, and
    # each other theorem has its axioms.
    assert result.returncode == 1
    assert "is false" in result.stdout
    printed = prover.printed_axioms(result.stdout)
    assert "sorryAx" in printed["Certificate.open_obligations"]
    assert set(printed["Certificate.cover_ok"]) <= PERMITTED


async def test_lean_accepts_the_certificate_of_a_version_with_an_annotation(
    tmp_path: Path,
) -> None:
    """The file reads the annotation in force for a paragraph, and the words of each block."""
    reading: Json = {"reader": oracle.B1, "units": [oracle.unit_at("u1", 0, 4)]}
    chosen, handle = await version(
        tmp_path, oracle.TERMS_DRAFT.source, reading, {"p02": oracle.TERMS_ROWS}
    )

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    assert '[include_str "../syntax/s1/p02.conllu"] annotations' in text
    assert 'include_str "../p03.words.json"] parts\n' in text
    # Two paragraphs have no annotation, so the audit does not certify the pack `clarity`.
    assert "bare := [{ number := 1 }, { number := 3 }], parsed := true }" in text
    assert "\ntheorem style_clarity :" not in text


async def test_lean_accepts_the_certificate_of_a_version_that_the_audit_certifies(
    tmp_path: Path,
) -> None:
    """With an annotation of each paragraph and a decision for each verb, `clarity` has a theorem.

    The local lexicon has a setting of the owner for a rule: the literal
    `settings` has it, and its `#guard` line reads the documents of the lexicon.
    """
    local: Json = {
        "schema": oracle.SCHEMA,
        "cls": {"animate": ["be"]},
        "rules": {"STY-P01": {"off": True}},
    }
    (tmp_path / "lexicon").mkdir()
    (tmp_path / "lexicon" / "local.json").write_text(json.dumps(local), encoding="utf-8")
    reading: Json = {"reader": oracle.B1, "units": [oracle.unit_at("u1", 0, 4)]}
    chosen, handle = await version(
        tmp_path, oracle.TERMS[1] + "\n", reading, {"p01": oracle.TERMS_ROWS}
    )

    path = await certificate(chosen, handle)
    result = await lean(path)

    assert_certified(result, path)
    text = path.read_text(encoding="utf-8")
    assert "{ verbs := [], nouns := [], bare := [], parsed := true }" in text
    assert "\ntheorem style_clarity :" in text
    assert '("STY-P01", { severity := none, budget := none, off := some true })' in text
    assert 'include_str "lexicon/local.json"] settings' in text


async def test_lean_accepts_the_certificate_of_a_text_with_the_marks_of_lean(
    tmp_path: Path,
) -> None:
    """A source and a reading with the marks of a comment and of a string are data."""
    chain: Json = {
        "id": "e1",
        "label": LABEL,
        "kind": "abstract",
        "mentions": [oracle.place_at(0, 2)],
    }
    chosen, handle = await version(tmp_path, MARKS, {"reader": oracle.B1, "chains": [chain]})

    path = await certificate(chosen, handle)

    assert_certified(await lean(path), path)


async def test_lean_rejects_the_certificate_after_a_change_of_a_file(tmp_path: Path) -> None:
    """Each file of the workspace that a literal restates has a `#guard` line that reads it."""
    reading: Json = {"reader": oracle.B1, "units": [oracle.unit_at("u1", 0, 4)]}
    chosen, handle = await version(
        tmp_path, oracle.TERMS_DRAFT.source, reading, {"p02": oracle.TERMS_ROWS}
    )
    path = await certificate(chosen, handle)
    directory = path.parent.parent
    empty = b"{}\n"
    changes: dict[str, tuple[Path, bytes]] = {
        "isSource": (directory / "source.md", b"Another text.\n"),
        "areBlocks": (directory / "blocks.json", empty),
        "areWords": (directory / "p02.words.json", empty),
        "isLexicon": (
            path.parent / "lexicon" / "base.json",
            b'{"schema": "baroco/0.1", "cls": {"new": ["word"]}}',
        ),
        "areSettings": (
            path.parent / "lexicon" / "house.json",
            b'{"schema": "baroco/0.1", "cls": {}, "rules": {"STY-P01": {"off": true}}}',
        ),
        "areAnnotations": (directory / "syntax" / "s1" / "p02.conllu", b"1\tThe\n"),
        "isReading": (directory / "readings" / "b1" / "reading.json", empty),
        "isProfile": (path.parent / "profiles" / "sceptic.json", empty),
    }
    assert sorted(changes) == sorted([*oracle.TIES, "isProfile"])

    for test, (file, content) in changes.items():
        before = file.read_bytes()
        file.write_bytes(content)
        result = await lean(path)
        file.write_bytes(before)

        assert result.returncode == 1, test
        assert result.stdout.count("did not evaluate to `true`") == 1, test
        assert f"Baroco.Cert.{test}" in result.stdout, test
    assert (await lean(path)).returncode == 0


async def test_a_text_of_a_client_is_data_of_the_file() -> None:
    """The marks of Lean in a text of a client are inside a literal, with their escapes."""
    request = request_text("certify", "text-with-the-marks-of-lean")
    result = await procs.run([str(BINARY), "certify"], stdin=request)
    text: str = json.loads(result.stdout)[FIELD]

    literal = 'label := "the \\"note\\" -/ of the café \\\\"'
    assert text.count(literal) == 1
    assert "'\\\\'" in text
    rest = text.replace(literal, "")
    # Each comment of the file is the comment of the file, of a definition or of a theorem.
    items = rest.count("\ndef ") + rest.count("\ntheorem ")
    assert rest.count("/-") == rest.count("-/") == items + 1


async def test_the_certificate_of_a_text_of_2000_words_builds_in_ten_minutes(
    tmp_path: Path,
) -> None:
    """The second acceptance condition of milestone M6 (the specification, section 18).

    The text has 28 paragraphs with more than 2,000 words, and the reading
    has a unit for the first sentence of each paragraph. Lean accepts the
    certificate file in less than 10 minutes, and each theorem has permitted
    axioms only. The kernel compares the keys of the words with the members
    of the classes of the lexicon as numbers: with strings, the file of this
    text takes more than 19 minutes.
    """
    paragraphs = long_draft().split("\n\n")[:PARAGRAPHS]
    text = "\n\n".join(paragraphs) + "\n"
    assert len(text.split()) > 2000  # noqa: PLR2004 - the number of words of the condition
    units = [
        oracle.unit_at(f"u{number}", 0, 13, f"p{number:02}") for number in range(1, PARAGRAPHS + 1)
    ]
    chosen, handle = await version(tmp_path, text, {"reader": oracle.B1, "units": units})
    path = await certificate(chosen, handle)

    run = await prover.check_certificate(REPO, path, budget=LIMIT, checker=NO_CHECKER)

    assert not run.stopped
    assert run.elaborated, run.output
    assert run.seconds < LIMIT
    names = [
        line.split()[1]
        for line in path.read_text(encoding="utf-8").splitlines()
        if line.startswith("theorem ")
    ]
    assert list(run.axioms) == [f"Certificate.{name}" for name in names]
    assert all(set(axioms) <= PERMITTED for axioms in run.axioms.values())
