"""The acceptance of milestone M5: appendix C of the specification, and the time of a step.

The specification, section 18, asks that the worked example of appendix C
gives the findings that the appendix states. The first test goes the whole
way with the tools of the server and with Lean: it opens the text, gives the
reading of the reader `b1` with its argument map and its forms, runs the
checks of the tiers T3 and T4, and reads the report. The five findings of the
appendix are in the report, each with its check, its severity and its words.

The second test is the performance condition of the tier (section 14): a
propositional step has its verdict in less than 0.2 seconds. The other
conditions of the milestone are those of the evaluation set E2
(`test_eval_e2.py`).

The third test is about the modal steps of milestone M7 (section 11.9): the
server runs Lean on the proof file of the first-order step of a modal step,
for each frame condition.
"""

import itertools
import time
from pathlib import Path
from typing import Any, cast

import e2
import pytest
from mcp import Client

from baroco_mcp import server
from tests import oracle
from tests.helpers import BINARY, settings, text_of

pytestmark = pytest.mark.anyio

Json = dict[str, Any]

READING: Json = oracle.WORKED_READING | {
    "units": oracle.WORKED_MAP_UNITS,
    "map": oracle.WORKED_MAP,
    "forms": oracle.WORKED_FORMS,
}
"""The reading of the reader `b1` (appendix C): the units, the answers, the argument map with
its two steps, the forms of the four propositions with the live alternative of the first
premise, and the gist."""

STATED = [
    ("LOG-GAP", "error", [(6, 7)]),
    ("LOG-ALT", "warn", [(0, 5)]),
    ("LOG-CIRCULAR", "note", [(7, 14)]),
    ("ARG-THESIS-OUT", "error", [(28, 33)]),
    ("READ-CLAIM-BARE", "warn", [(0, 5), (15, 26)]),
]
"""The findings of appendix C, in its order: the check, the severity, and the words of each
place. The fifth finding of the appendix has two places: the report has a finding for each."""

SECONDS = 0.2
"""The time limit of the performance condition: `check` at tier T4 on a propositional step."""

LETTERS = 8
"""The number of the letters of the long step of the performance test: its truth table has
256 rows."""

LIBERTIES = {
    "s1": ["tense-dropped"],
    "s2": ["tense-dropped", "donkey-as-universal", "conditional-as-material"],
}
"""The liberties that the verdict of each step rests on (appendix C)."""


MODAL_SIGNATURE: Json = {
    "preds": oracle.WORKED_SIGNATURE["preds"] | oracle.LETTERS,
    "modals": oracle.MODALS
    | {
        "ought": {
            "frame": "KD45",
            "box": "it is a duty that {0}",
            "dia": "it is permitted that {0}",
        },
        "holds": {"frame": "T", "box": "it holds that {0}", "dia": "it can hold that {0}"},
        "shown": {"frame": "S4", "box": "it is shown that {0}", "dia": "it is open that {0}"},
    },
}
"""The signature of the modal steps: the letters `Rain` and `Wet`, and a modality for each
frame condition."""

MODAL_STEPS = [
    # K: what must follow from a thing that must be so must be so.
    ("box[may] (Rain -> Wet) & box[may] Rain", "box[may] Wet", "valid", {"may": "K"}),
    # T: what holds is so.
    ("box[holds] Rain", "Rain", "valid", {"holds": "T"}),
    # S4: what is shown is shown to be shown.
    ("box[shown] Rain", "box[shown] box[shown] Rain", "valid", {"shown": "S4"}),
    # S5: what can be so for the author is known to be so.
    ("dia[know] Rain", "box[know] dia[know] Rain", "valid", {"know": "S5"}),
    # KD45: a duty is permitted, and a duty is no fact.
    ("box[ought] Rain", "dia[ought] Rain", "valid", {"ought": "KD45"}),
    ("box[ought] Rain", "Rain", "invalid", {"ought": "KD45"}),
    # Two modalities in one step.
    ("box[know] box[shown] Rain", "box[shown] Rain", "valid", {"know": "S5", "shown": "S4"}),
    # With no frame condition, what must be so is not so in a world with no possible world.
    ("box[may] Rain", "Rain", "invalid", {"may": "K"}),
]
"""Modal steps: the form of the premise, the form of the conclusion, the verdict, and the frame
conditions that the verdict assumes."""


def places_of(findings: list[Json], check: str) -> list[tuple[str, tuple[int, int]]]:
    """Return the severity and the words of each finding of a check, in the order of the text."""
    return [
        (finding["severity"], (finding["span"][0], finding["span"][1]))
        for finding in findings
        if finding["check"] == check
    ]


async def test_appendix_c_gives_its_findings_from_the_text_to_the_report(tmp_path: Path) -> None:
    """The worked example of the specification has the five findings that appendix C states.

    The server runs Lean on the proof file of the second step: the step is
    valid by a proof of the tactic set. The first step has a countermodel with
    two things, and no countermodel with one thing.
    """
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = str(opened.structured_content["doc"])
        put = await client.call_tool("reading_put", {"doc": handle, **READING})
        before = await client.call_tool("doc_status", {"doc": handle, "profile": "sceptic"})
        asked = {"doc": handle, "reader": "b1", "tiers": ["T3", "T4"], "profile": "sceptic"}
        checked = await client.call_tool("check", asked)
        after = await client.call_tool("doc_status", {"doc": handle, "profile": "sceptic"})
        report = await client.call_tool(
            "report", {"doc": handle, "format": "json", "profile": "sceptic"}
        )
        shown = await client.call_tool("report", {"doc": handle, "profile": "sceptic"})
        drawn = await client.call_tool("report", {"doc": handle, "format": "argdown"})

    # The map of the reading is an Argdown document: the two steps of the appendix.
    assert text_of(drawn).startswith(f"# Argument maps of {handle}\n\n## Reader b1\n\n[b1 C1]: ")
    assert "\n\n<b1 s1>\n\n(1) [b1 P1]\n--\ndeductive\n--\n(2) [b1 C1]\n\n" in text_of(drawn)
    assert drawn.structured_content["format"] == "argdown"

    # The reading is accepted, and it leaves no obligation open.
    assert put.structured_content["accepted"]
    assert put.structured_content["open_total"] == 0
    # Before the checks of tier T4, the proof of the second step has no run: the next call is
    # `check`. After them, each finding is there, and the next call is `report`.
    assert before.structured_content["next"] == "check"
    assert after.structured_content["next"] == "report"

    # The verdicts (appendix C): the first step is not valid with the first reading of its
    # premise, and valid with the live alternative. The second step is valid.
    steps = {step["id"]: step for step in cast("list[Json]", checked.structured_content["steps"])}
    first, second = steps["s1"], steps["s2"]
    assert (first["verdict"], first["certificate"]) == ("invalid", "model")
    assert first["alternatives"] == [
        {"prop": "P1", "alt": 1, "verdict": "valid", "certificate": "table"}
    ]
    assert (second["verdict"], second["certificate"]) == ("valid", "script")
    assert {name: step["liberties"] for name, step in steps.items()} == LIBERTIES
    # The premises have a model, and so have the commitments of the author.
    assert first["consistency"] == second["consistency"] == "consistent"
    assert checked.structured_content["commitments"]["consistency"] == "consistent"
    # The server ran each proof file, and it keeps the run of the proof of the second step.
    assert not any(line.startswith("Proof files") for line in text_of(checked).splitlines())
    assert len(list((tmp_path / "docs").glob("*/proofs/*.json"))) == 1
    # The thesis rests on the first step, which is out.
    assert (first["label"], second["label"]) == ("out", "out")

    # The report has the five findings of the appendix.
    content = cast("Json", report.structured_content["report"])
    findings = [
        finding
        for paragraph in cast("list[Json]", content["paragraphs"])
        for finding in cast("list[Json]", paragraph["findings"])
    ]
    for check, severity, spans in STATED:
        assert places_of(findings, check) == [(severity, span) for span in spans], check
    # The report prints the situation with two events for the gap: no situation with one
    # thing refutes the step.
    (gap,) = [finding for finding in findings if finding["check"] == "LOG-GAP"]
    assert "The situation has 2 things: a and b." in gap["message"]
    assert "a is an event. b is an event." in gap["message"]
    # The step is valid with the reading that the reader gave as live, and the conclusion
    # then repeats the premise.
    (alternative,) = [finding for finding in findings if finding["check"] == "LOG-ALT"]
    assert "is valid if" in alternative["message"]
    (circular,) = [finding for finding in findings if finding["check"] == "LOG-CIRCULAR"]
    assert circular["message"].startswith("On the reading that makes the step s1 valid")
    (thesis,) = [finding for finding in findings if finding["check"] == "ARG-THESIS-OUT"]
    assert "the only step that concludes C1, s1, is out" in thesis["message"]
    # Each other finding of the report is the live alternative of the first sentence as the
    # reader gave it: a finding of tier T2 about the same words as the second finding.
    others = [
        finding for finding in findings if finding["check"] not in {name for name, *_ in STATED}
    ]
    assert [(finding["check"], finding["span"]) for finding in others] == [("DIFF-SCOPE", [0, 6])]
    assert content["document"] == []

    # The report says what tier T4 knows of the reading, and the text has each finding.
    (known,) = cast("list[Json]", content["validity"])
    assert (known["reader"], known["awaited"]) == ("b1", 0)
    lines = text_of(shown).splitlines()
    assert "- Tier T4: the readings of b1." in lines
    for check, severity, spans in STATED:
        for start, stop in spans:
            assert any(f" {check} {severity}, words [{start}, {stop}) " in line for line in lines)


def chain(letters: int) -> e2.Item:
    """Return a propositional argument with a chain of conditionals over some letters.

    The premises say that each letter gives the next one, and that the first
    letter is true. The conclusion is the last letter: the truth table shows
    the step, and the conclusion needs each premise.
    """
    names = [f"L{number}" for number in range(1, letters + 1)]
    links = [f"{first} -> {second}" for first, second in itertools.pairwise(names)]
    premises = (*links, names[0])
    sentences = [f"Claim {number} is true." for number in range(1, len(premises) + 1)]
    signature = {
        "preds": {name: {"arity": 0, "say": f"the letter {name} is true"} for name in names},
        "consts": {},
    }
    text = " ".join([*sentences, "So the last claim is true."])
    return e2.Item("chain", "propositional", "valid", "", text, signature, premises, names[-1])


async def test_a_propositional_step_has_its_verdict_in_a_fifth_of_a_second(tmp_path: Path) -> None:
    """`check` at tier T4 gives the verdict of a propositional step in less than 0.2 seconds.

    The steps are those of the propositional arguments of the evaluation set
    E2, and a chain of conditionals over 8 letters. The time is that of the
    whole call of the tool: the server reads the workspace, and the executable
    computes the verdict, the need for each premise and the labels of the
    steps. No such step needs Lean.
    """
    items = [item for item in e2.load(e2.CORPUS) if item.kind == "propositional"]
    elapsed: dict[str, float] = {}
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        for item in [*items, chain(LETTERS)]:
            opened = await client.call_tool("doc_open", {"text": item.text + "\n"})
            doc = str(opened.structured_content["doc"])
            asked = await client.call_tool("obligations", {"doc": doc, "kinds": ["UNIT"]})
            sentences = [
                {"para": obligation["para"], "span": obligation["span"]}
                for obligation in cast("list[Json]", asked.structured_content["obligations"])
            ]
            put = await client.call_tool(
                "reading_put", {"doc": doc, **e2.reading_of(item, sentences)}
            )
            assert put.structured_content["accepted"], item.name
            start = time.perf_counter()
            checked = await client.call_tool(
                "check", {"doc": doc, "reader": e2.READER["id"], "tiers": ["T4"]}
            )
            elapsed[item.name] = time.perf_counter() - start
            (step,) = cast("list[Json]", checked.structured_content["steps"])
            assert step["verdict"] == item.status, item.name
            assert step.get("certificate") in {"table", "model"}, item.name
    slow = {name: f"{seconds:.2f}" for name, seconds in elapsed.items() if seconds >= SECONDS}
    assert not slow, f"check at T4 took {SECONDS} seconds or more: {slow}"


async def test_lean_proves_the_modal_steps_of_each_frame_condition(tmp_path: Path) -> None:
    """A modal step has its verdict from the tools of the server, with Lean for a valid step.

    The reading has one step, from the first premise of the worked example to
    its first conclusion. Each case gives modal forms to the two propositions.
    The truth table shows no step of the cases: a valid step has a proof of
    the tactic set that Lean checks, for the first-order step with the frame
    conditions as premises. A step that is not valid has a Kripke model as its
    countermodel.
    """

    def form(text: str) -> Json:
        letters = [name for name in oracle.LETTERS if name in text]
        return {"form": text, "lex": [{"sym": name, "implicit": True} for name in letters]}

    first = [step for step in oracle.WORKED_MAP["steps"] if step["id"] == "s1"]
    reading: Json = READING | {
        "map": oracle.WORKED_MAP | {"steps": first},
        "forms": oracle.WORKED_FORMS | {"sig": MODAL_SIGNATURE},
    }
    async with Client(server.build_server(settings(BINARY, tmp_path))) as client:
        opened = await client.call_tool("doc_open", {"text": oracle.WORKED_EXAMPLE + "\n"})
        handle = str(opened.structured_content["doc"])
        put = await client.call_tool("reading_put", {"doc": handle, **reading})
        assert put.structured_content["accepted"]
        for premise, conclusion, verdict, frames in MODAL_STEPS:
            forms = {"P1": form(premise), "C1": form(conclusion)}
            changed = await client.call_tool(
                "reading_put",
                {"doc": handle, "reader": oracle.B1, "forms": {"props": forms}},
            )
            assert changed.structured_content["accepted"], premise
            checked = await client.call_tool(
                "check", {"doc": handle, "reader": "b1", "tiers": ["T4"]}
            )
            (step,) = cast("list[Json]", checked.structured_content["steps"])
            certificate = "script" if verdict == "valid" else "model"
            assert (step["verdict"], step.get("certificate")) == (verdict, certificate), premise
            assert step["frames"] == frames, premise
            if verdict == "invalid":
                (gap,) = [
                    finding
                    for finding in cast("list[Json]", checked.structured_content["findings"])
                    if finding["check"] == "LOG-GAP"
                ]
                assert "possible world" in gap["message"], premise
