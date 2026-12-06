"""The MCP server of baroco.

Each tool is one subcommand of the `baroco` executable, with the same name.
A tool reads from the workspace what the subcommand needs, sends one request,
and stores in the workspace what the response has for it: the layer records
in the field `records`, the new records of the findings log in the field
`append`, the local lexicon in the field `local`, the syntax annotation of a
paragraph in the field `annotation`, the syntax annotations of a new version
in the field `annotations`, the record of the reading of a reader in the
field `reading`, the records of the readings of a new version in the field
`readings`, the record of the intent sheet in the field `intent`, and the
certificate file with the record of its job in the fields `cert` and
`job_record`. The result of the tool is the field `text` for the reader, and the
response without these fields as structured content. An error of the tool
carries the text that says how to correct the input.

A tool that reads the workspace and then writes to it holds a lock, so two
calls cannot give the same id to two findings.

The tools are in six groups: the tools that make a version of a document,
the tools that only read, the tool for the lexicon, the tools that give
findings and record decisions about them, the tools of a reader (the packet
of a blind reader, and the tools that take the layers of a reader and the
intent sheet of the author), and the tools of the certificate of a document.

Lean runs as a child of the server, for the proof of a step and for the
certificate file of a version. The server runs one Lean job at a time. The
run of Lean on a certificate file is a job that outlives the call of the
tool `certify`: the tool `job` gives its state. When the server stops, it
stops each job.

A check of the coherence of a text assumes a reader. The server reads the
profile of this reader from the directory `profiles/` of the repository, by
its name, and gives the document to the subcommand. A tool with an optional
profile takes the profile `specialist` when the caller names none.
"""

import contextlib
import functools
import os
import time
from collections.abc import AsyncGenerator, Awaitable, Callable, Mapping, Sequence
from dataclasses import dataclass, field
from datetime import UTC, datetime
from importlib.metadata import version
from pathlib import Path
from typing import Any, ParamSpec, cast

import anyio
from anyio.abc import TaskGroup
from mcp.server import MCPServer
from mcp.server.context import CallNext, HandlerResult, ServerMiddleware, ServerRequestContext
from mcp.server.mcpserver.exceptions import ToolError
from mcp.types import CallToolResult, TextContent

from baroco_mcp import JSON, parser, procs, prover, store

REPO = Path(__file__).resolve().parents[2]
"""The root of the repository. The executable and the Lean library are in it."""

TOOLS = (
    "guide",
    "doc_open",
    "doc_revise",
    "doc_status",
    "words",
    "style_check",
    "lexicon",
    "finding_set",
    "report",
    "syntax_put",
    "syntax_parse",
    "obligations",
    "blind_packet",
    "reading_put",
    "intent_put",
    "source_put",
    "diff",
    "check",
    "reader_state",
    "certify",
    "job",
)
"""The tools, in the order of the tool list. The order is fixed."""

STORED = frozenset(
    {
        "records",
        "append",
        "local",
        "annotation",
        "annotations",
        "reading",
        "readings",
        "intent",
        "prove",
        "cert",
        "job_record",
        "parse",
    }
)
"""The fields of a response that are for the workspace or for the server, and not for the
client."""

VERSION = version("baroco-mcp")
"""The version of the server. A run of a proof file has the version of the server that made
it."""

PROOF_ROUNDS = 4
"""The largest number of times that one check runs the proof files that its verdicts wait
for. A step waits for two files at most, one after the other."""

MAX_BUDGET = 600.0
"""The largest number of seconds that a caller can give to the proof of one step."""

CALL_SECONDS = 60.0
"""The time limit for one call of the executable."""

DEFAULT_PROFILE = "specialist"
"""The profile of the reader that a check assumes when the caller names none."""

INSTRUCTIONS = (
    "baroco checks a draft of argumentative prose and reports findings that point at exact "
    "words. Call the tool `guide` first: it lists the topics and the recommended first call."
)


@dataclass(frozen=True, slots=True)
class Settings:
    """Where the server finds the executable and keeps its files."""

    binary: Path
    """The `baroco` executable."""
    workspace: Path
    """The workspace directory."""
    lexicon: Path
    """The directory of the base lexicon and the house lexicon."""
    profiles: Path
    """The directory of the profiles of the assumed readers."""
    project: Path
    """The directory of the Lean project of the library: Lean runs on a proof file in it."""
    lean: tuple[str, ...]
    """The command that runs Lean on a file with the library of the project."""
    checker: tuple[str, ...]
    """The command of the kernel checker that replays a certificate file."""
    parser: tuple[str, ...]
    """The command of the parser of Universal Dependencies. It is empty if the server has no
    parser."""


def settings(environ: Mapping[str, str], start: Path) -> Settings:
    """Return the settings for a server that starts in the directory `start`."""
    return Settings(
        binary=REPO / ".lake" / "build" / "bin" / "baroco",
        workspace=store.workspace_root(environ, start),
        lexicon=REPO / "lexicon",
        profiles=REPO / "profiles",
        project=REPO,
        lean=prover.COMMAND,
        checker=prover.CHECKER,
        parser=parser.command(environ),
    )


Parameters = ParamSpec("Parameters")


def tool(
    function: Callable[Parameters, Awaitable[CallToolResult]],
) -> Callable[Parameters, Awaitable[CallToolResult]]:
    """Make a tool from a function: each error that the function expects becomes a tool error.

    The expected errors are a rejected request, a fault of the executable and
    a fault of the workspace. The text of the tool error is the text of the
    error, which says how to correct the call.
    """

    @functools.wraps(function)
    async def wrapped(*args: Parameters.args, **kwargs: Parameters.kwargs) -> CallToolResult:
        try:
            return await function(*args, **kwargs)
        except (procs.Rejected, procs.Failed, store.StoreError) as error:
            raise ToolError(str(error)) from error

    return wrapped


async def ask(binary: Path, subcommand: str, arguments: Mapping[str, JSON]) -> dict[str, JSON]:
    """Send the arguments that are not `None` to a subcommand and return its response.

    Raises:
        procs.Rejected: The subcommand rejected the request.
        procs.Failed: The executable has a fault.

    """
    request = {name: value for name, value in arguments.items() if value is not None}
    return await procs.call(binary, subcommand, request, timeout=CALL_SECONDS)


async def run_proofs(
    context: "Context", doc: str, files: Sequence[Mapping[str, JSON]], budget: float
) -> bool:
    """Run Lean on some proof files, one at a time, and keep the record of each run.

    `files` are the proof files that a response of `check` has in its field
    `prove`, and `budget` is the number of seconds of each run. A run waits
    for the end of each other run of Lean of the server. The result is
    `False` if Lean cannot start: the server then runs no more files.
    """
    chosen = context.settings
    for file in files:
        proof, source = str(file["id"]), str(file["source"])
        try:
            async with context.lean:
                run = await prover.prove(chosen.project, source, budget=budget, command=chosen.lean)
        except OSError:
            return False
        record = store.proof_record(proof, run, budget=budget, version=VERSION)
        store.save_proof(chosen.workspace, doc, record, source)
    return True


def result(response: Mapping[str, JSON]) -> CallToolResult:
    """Return the result of a tool for a response of a subcommand.

    The field `text` is the text for the reader. The response without the
    fields of `STORED`, which are for the workspace or for the server, is the
    structured content.
    """
    text = TextContent(type="text", text=str(response.get("text", "")))
    structured = {name: value for name, value in response.items() if name not in STORED}
    return CallToolResult(content=[text], structured_content=structured)


async def read_draft(text: str | None, path: str | None, what: str = "draft") -> str:
    """Return a text that a caller gave as text or as the path of a file.

    `what` names the text for a message: a draft, or a source.

    Raises:
        ToolError: The caller gave both or neither, or the file is not a readable UTF-8 text.

    """
    if text is not None and path is not None:
        message = f"Give the text of the {what} or the path of its file, not both."
        raise ToolError(message)
    if text is not None:
        return text
    if path is None:
        message = f"Give the text of the {what} or the path of its file."
        raise ToolError(message)
    try:
        return (await anyio.Path(path).read_bytes()).decode()
    except OSError as error:
        message = f'The file "{path}" cannot be read ({error.strerror}).'
        raise ToolError(message) from error
    except UnicodeDecodeError as error:
        message = f'The file "{path}" is not UTF-8 text.'
        raise ToolError(message) from error


def error_text(result: HandlerResult) -> str | None:
    """Return the text of a tool result that is an error, and `None` for each other result."""
    wire: Mapping[str, Any] = result if isinstance(result, Mapping) else {}
    if not wire.get("isError"):
        return None
    return "\n".join(str(block.get("text", "")) for block in wire.get("content", []))


def call_logger(workspace: Path) -> ServerMiddleware[Any]:
    """Return a middleware that appends each tool call to the call log of `workspace`."""

    async def log_tool_call(
        ctx: ServerRequestContext[Any, Any], call_next: CallNext
    ) -> HandlerResult:
        if ctx.method != "tools/call":
            return await call_next(ctx)
        started = time.monotonic()
        result = await call_next(ctx)
        message = error_text(result)
        record = store.call_record(
            tool=str((ctx.params or {}).get("name")),
            at=datetime.now(UTC),
            seconds=time.monotonic() - started,
            outcome="result" if message is None else "error",
            message=message,
        )
        store.log_call(workspace, record)
        return result

    return log_tool_call


Tool = Callable[..., Awaitable[CallToolResult]]
"""A tool of the server: a function that the server gives to a client."""


@dataclass(slots=True)
class Jobs:
    """The jobs of one server: its runs of Lean on certificate files."""

    group: TaskGroup | None = None
    """The task group of the jobs, while the server runs."""
    scopes: dict[str, tuple[str, anyio.CancelScope]] = field(
        default_factory=dict[str, tuple[str, anyio.CancelScope]]
    )
    """For the handle of a version: the handle of its job that runs, and the scope that
    stops this job."""

    def is_running(self, job: str) -> bool:
        """Say whether the server runs Lean for a job now, or will do so."""
        return any(name == job for name, _ in self.scopes.values())


@dataclass(frozen=True, slots=True)
class Context:
    """What each tool of one server shares."""

    settings: Settings
    writing: anyio.Lock
    """A tool that reads the workspace and then writes to it holds this lock."""
    lean: anyio.Lock
    """A run of Lean holds this lock: the server runs one Lean job at a time."""
    jobs: Jobs
    """The runs of Lean on certificate files."""


def stored_runs(settings: Settings, doc: str) -> dict[str, JSON]:
    """Return the runs of the proof files of a document, for a tool that runs no proof file.

    The runs are for the field `proofs` of a request. A run that used its time
    with less than the usual budget is not in the result: a check of tier T4
    runs its proof file again.
    """
    return store.load_proofs(settings.workspace, doc, version=VERSION, budget=prover.BUDGET)


def document_tools(context: Context) -> list[Tool]:
    """Return the tools that make a version of a document."""
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def doc_open(
        text: str | None = None,
        path: str | None = None,
        title: str | None = None,
        packs: list[str] | None = None,
    ) -> CallToolResult:
        """Open a draft and get the handle of its first version.

        Give the text of the draft, or the path of a file that holds the text,
        not both. The result has the handle of the document, for example
        `essay-3f9a@v001`, the paragraphs with their ids and word counts, and
        the findings of the style rules that need only the words and the
        Markdown structure. Give the handle to the other tools.

        Args:
            text: The text of the draft, in Markdown.
            path: The path of a UTF-8 file that holds the text of the draft.
            title: A title. The id of the document takes its name from the title.
            packs: The packs of style rules that run: `tropes`, `clarity`, `format`,
                `estimative`, `scholarly`. Without this argument, each pack runs.

        """
        draft = await read_draft(text, path)
        lexicon = store.load_lexicon(chosen.lexicon, workspace)
        request = {
            "text": draft,
            "title": title,
            "packs": packs,
            "lexicon": lexicon,
            "sources": store.load_sources(workspace),
        }
        async with writing:
            response = await ask(binary, "doc_open", request)
            store.save_document(workspace, response, draft)
        return result(response)

    @tool
    async def doc_revise(
        doc: str,
        text: str | None = None,
        path: str | None = None,
        packs: list[str] | None = None,
    ) -> CallToolResult:
        """Make the next version of a document from its revised text.

        Give the handle of the last version of the document, and the whole
        revised text or the path of its file, not both. The result has the
        handle of the new version: use it in each later call. A paragraph of
        the earlier version keeps its id, with the status `unchanged` or
        `changed`. A paragraph with the status `new` gets a new id. The result
        also names the removed paragraphs and gives the findings. A finding
        that is in the two versions keeps its id and its decision. A finding
        with the decision `fixed` that the text still has is open again. The
        new version takes the syntax annotations of the paragraphs that it
        keeps. The result names the annotations that are stale: a paragraph
        with other words needs a new annotation.

        Args:
            doc: The handle of the last version of the document, for example `essay-3f9a@v001`.
            text: The revised text of the draft, in Markdown.
            path: The path of a UTF-8 file that holds the revised text.
            packs: The packs of style rules that run: `tropes`, `clarity`, `format`,
                `estimative`, `scholarly`. Without this argument, each pack runs.

        """
        draft = await read_draft(text, path)
        async with writing:
            store.require_last_version(workspace, doc)
            request = {
                **store.load_version(workspace, doc),
                "doc": doc,
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "readings": store.load_readings(workspace, doc),
                "intent": store.load_intent(workspace, doc),
                "text": draft,
                "packs": packs,
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "sources": store.load_sources(workspace),
            }
            response = await ask(binary, "doc_revise", request)
            store.save_revision(workspace, doc, response, draft)
        return result(response)

    @tool
    async def source_put(
        key: str, text: str | None = None, path: str | None = None
    ) -> CallToolResult:
        """Register the text of a source that a document cites.

        Give the citation key of the source, and its text or the path of a
        file that holds the text, not both. The style rule `STY-Q02` then
        compares the words of each quotation with the text of the source that
        a citation of the quotation names, as in `"the result is robust"
        [@smith2020, p. 4]`. The rule reads a quotation only if each source
        that its citations name has a registered text. The documents of the
        workspace share the source texts, and a later text of a source takes
        the place of the earlier one. The result says how many words the text
        has.

        Args:
            key: The citation key of the source, for example `smith2020`.
            text: The text of the source: plain text or Markdown.
            path: The path of a UTF-8 file that holds the text of the source.

        """
        source = await read_draft(text, path, "source")
        async with writing:
            response = await ask(binary, "source_put", {"key": key, "text": source})
            store.save_source(workspace, key, source)
        return result(response)

    return [doc_open, doc_revise, source_put]


def reading_tools(context: Context) -> list[Tool]:
    """Return the tools that read a version of a document and write nothing."""
    chosen = context.settings
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def guide(topic: str | None = None, section: str | None = None) -> CallToolResult:
        """Give the usage text and the protocol texts of baroco.

        With no topic, the result lists the topics with the sections of each
        topic, and the recommended first call. With a topic, the result is the
        text of that topic. With a topic and a section, the result is the text
        of that section only.

        Args:
            topic: The name of a topic, for example `usage`.
            section: The name of a section of the topic, for example `Readings`.

        """
        return result(await ask(binary, "guide", {"topic": topic, "section": section}))

    @tool
    async def doc_status(doc: str, profile: str | None = None) -> CallToolResult:
        """Say where the work on a version of a document is, and which call is next.

        The result has the state of the layers of each paragraph, the number
        of findings of each tier with the number of open findings, and the
        tool to call next. A layer is `current`, `stale` or `absent`. A stale
        record is the record of another text, and it takes no part in a
        check. The layer of syntax has a state for each reader who gave an
        annotation. Tier T3 counts the findings of the checks of the
        coherence of the text for a profile, and tier T4 counts the findings
        of the checks of the validity of the steps, for each reading with
        forms. The verdicts rest on the runs of proof files that a check of
        tier T4 made: this tool runs no proof file, and it names `check` as
        the next call if a proof file has no run. The call changes nothing in
        the workspace.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            profile: The name of the profile of the reader that tier T3 assumes:
                `specialist`, `layperson` or `sceptic`. Without this argument, the
                profile is `specialist`.

        """
        request = {
            **store.load_version(workspace, doc),
            "doc": doc,
            "lexicon": store.load_lexicon(chosen.lexicon, workspace),
            "log": store.load_log(workspace, doc),
            "records": store.load_layers(workspace, doc),
            "syntax": store.load_annotations(workspace, doc),
            "readings": store.load_readings(workspace, doc),
            "intent": store.load_intent(workspace, doc),
            "profile": store.load_profile(chosen.profiles, profile or DEFAULT_PROFILE),
            "proofs": stored_runs(chosen, doc),
            "sources": store.load_sources(workspace),
        }
        return result(await ask(binary, "doc_status", request))

    @tool
    async def words(doc: str, paras: list[str]) -> CallToolResult:
        """Give the word tables of some paragraphs of a document.

        Each line of a table has the number of a word in its paragraph, a tab
        and the word. An annotation refers to a word by this number. The first
        word of a paragraph has the number 0.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            paras: The ids of the paragraphs, for example `["p01", "p02"]`.

        """
        request = {**store.load_version(workspace, doc), "paras": paras}
        return result(await ask(binary, "words", request))

    @tool
    async def obligations(
        doc: str, paras: list[str] | None = None, kinds: list[str] | None = None
    ) -> CallToolResult:
        """Give the obligations of a document: the questions that a reader of the text answers.

        The sentences and the trigger forms of the lexicon raise the
        obligations. A sentence raises a `UNIT`, and a `QUEST` too if it ends
        in a question mark. A pronoun raises a `REF`, a connective a `CONN`, a
        reporting verb an `ATTR`, a word of assurance a `STANCE`, a forward
        reference a `PROM` and a back reference a `BACK`. A modal word raises
        a `MODAL`, a quantifier a `QUANT`, a sentence with two scope-bearing
        words a `SCOPE`, a negation with a correction after it a `NEGC`, the
        word `from` with the word `to` after it a `RANGE`, a comparative
        with no `than` after it a `CMP`, a form that introduces an example an
        `EX`, and the first use of a technical term a `TERM`. In a paragraph
        with a syntax annotation, a singular noun phrase with the determiner
        `the` and no earlier mention raises a `DEF`, and the head of each
        clause raises a `UNIT` too. A quotation raises a `QUOTE`, and a
        sentence with a citation raises a `CITE`. Each
        obligation has its id, its words as a span of word numbers, and its
        question. The result also counts the places where a narrow form, such
        as `that`, raised no obligation. The call changes nothing in the
        workspace.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            paras: The ids of the paragraphs, for example `["p01", "p02"]`. Without this
                argument, the result has the obligations of each paragraph.
            kinds: The kinds of obligation, for example `["REF", "CONN"]`. Without this
                argument, the result has each kind.

        """
        request = {
            **store.load_version(workspace, doc),
            "lexicon": store.load_lexicon(chosen.lexicon, workspace),
            "syntax": store.load_annotations(workspace, doc),
            "paras": paras,
            "kinds": kinds,
        }
        return result(await ask(binary, "obligations", request))

    @tool
    async def reader_state(doc: str, reader: str, profile: str, at: str) -> CallToolResult:
        """Give the state of a reader after a unit of a reading.

        A reader takes a text in from its first unit to its last one. The
        state says what the reader has after a unit: the terms that the text
        has defined, the chains that it has introduced, the commitments of
        each holder with their grounds, the suppositions that are open, the
        questions with no answer yet, the promises that the text has not kept
        yet, and the objections with no reply of the author yet. The result
        also has what the unit added to the state, and what it removed from
        the state. Each commitment says whether the profile accepts its
        ground as support. Use the tool to see what a reader has at a place
        of the text, for example at the unit of a finding. The call changes
        nothing in the workspace.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            reader: The name of the reader whose reading gives the units, for example `b1`.
            profile: The name of the profile of the assumed reader: `specialist`,
                `layperson` or `sceptic`.
            at: The id of a unit of the reading, for example `u3`. The last unit of the
                reading gives the state at the end of the text.

        """
        request = {
            **store.load_version(workspace, doc),
            "lexicon": store.load_lexicon(chosen.lexicon, workspace),
            "syntax": store.load_annotations(workspace, doc),
            "readings": store.load_readings(workspace, doc),
            "reader": reader,
            "profile": store.load_profile(chosen.profiles, profile),
            "at": at,
        }
        return result(await ask(binary, "reader_state", request))

    return [guide, doc_status, words, obligations, reader_state]


def lexicon_tools(context: Context) -> list[Tool]:
    """Return the tool for the lexicon. It reads the lexicon, and one operation writes to it."""
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def lexicon(
        op: str,
        cls: str | None = None,
        doc: str | None = None,
        entries: dict[str, dict[str, str | list[str]]] | None = None,
        reader: str | None = None,
    ) -> CallToolResult:
        """Show the lexicon, list the words that nobody classified, or record decisions.

        The lexicon is the base lexicon, the house lexicon of the owner and
        the local lexicon of the workspace, merged in this order. A finding
        of a style rule names the class of its word, for example `class
        stock`.

        Args:
            op: The operation. `get` gives each class with its members, the register of
                each word that has one, the senses of each term that has them, and the
                members that a document drops. `audit`
                lists the words of a document that are not in the list of common words
                and have no register: each of them needs a register. With syntax
                annotations, it also lists the verbs with no decision on the class
                `animate` and the nouns that look like nominalisations with no decision
                on the class `nominal`. `put` records the decisions of a reader in the
                local lexicon of the workspace: registers, members of classes, and the
                senses of technical terms.
            cls: With `get`: the name of one class, for example `stock`. The result then
                has this class only, and its text lists the members.
            doc: With `audit`: the handle of a version of a document, for example
                `essay-3f9a@v001`.
            entries: With `put`: the decisions, for example
                `{"register": {"supervenience": "technical", "hume": "proper"}}`. A word
                is in lower case, and a register is `technical` (a term of a field),
                `proper` (a proper name), `rare` (an uncommon word that is no term) or
                `plain`. The field `cls` adds members to classes, for example
                `{"cls": {"animate": ["argue"], "nominal": ["payment"]}}`: a member is a
                word in lower case, or a lemma and a part of speech such as `lead/VERB`.
                The field `sense` gives the senses of a technical term that the text
                uses in more than one sense, for example
                `{"sense": {"cause": ["efficient", "final"]}}`: each use of the term
                then has a question for its sense.
            reader: With `put`: the name of the reader who decided, for example `b1` or
                `owner`.

        """
        if (op == "audit") != (doc is not None):
            message = (
                "The operation audit needs the handle of a document in the argument doc."
                if doc is None
                else "Only the operation audit takes a document. Leave out the argument doc."
            )
            raise ToolError(message)
        async with writing:
            request: dict[str, JSON] = {
                "op": op,
                "cls": cls,
                "entries": cast("JSON", entries),
                "reader": reader,
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
            }
            if doc is not None:
                request |= store.load_version(workspace, doc)
                request |= {
                    "doc": doc,
                    "common": store.load_common_words(chosen.lexicon),
                    "syntax": store.load_annotations(workspace, doc),
                }
            response = await ask(binary, "lexicon", request)
            if "local" in response:
                store.save_local_lexicon(workspace, response["local"])
        return result(response)

    return [lexicon]


def finding_tools(context: Context) -> list[Tool]:
    """Return the tools that give findings and record decisions about them."""
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def style_check(
        doc: str, packs: list[str] | None = None, paras: list[str] | None = None
    ) -> CallToolResult:
        """Run the style rules on a document.

        The result has the findings, each with the words that it points at,
        and the list of rules. A rule that did not run names the layer that it
        needs. The rules read the syntax annotations of the document, where a
        reader gave them: the result names the annotation in force for each
        paragraph, and it has the warnings and the notes of each annotation.
        Some rules read the readings of the document too: a finding that rests
        on a reading names its reader. The result does not have the findings
        of the readings themselves: `report` has them. The result lists 30
        findings at most and counts all of them.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            packs: The packs of style rules that run: `tropes`, `clarity`, `format`,
                `estimative`, `scholarly`. Without this argument, each pack runs.
            paras: The ids of paragraphs, for example `["p02"]`. With this argument, the
                result lists the findings in these paragraphs only.

        """
        async with writing:
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "readings": store.load_readings(workspace, doc),
                "sources": store.load_sources(workspace),
                "packs": packs,
                "paras": paras,
            }
            response = await ask(binary, "style_check", request)
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    @tool
    async def finding_set(
        doc: str, finding: str, status: str, reason: str | None = None, blame: str | None = None
    ) -> CallToolResult:
        """Record what the owner decided about a finding.

        Read the words that the finding quotes first. If the reading is wrong,
        set `reading-error`. If the text is at fault and is now corrected, set
        `fixed`. To accept the finding as it is, set `waived` and give the
        reason. `open` removes an earlier decision. The decision is a new
        record of the findings log; no record changes.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            finding: The id of the finding, for example `F-0012`.
            status: `fixed`, `reading-error`, `waived` or `open`.
            reason: The reason for the decision. A waiver needs a reason.
            blame: What is at fault: `text`, `reading`, `lexicon` or `tool`. Without this
                argument, the blame follows from the status.

        """
        async with writing:
            request = {
                "log": store.load_log(workspace, doc),
                "finding": finding,
                "status": status,
                "reason": reason,
                "blame": blame,
            }
            response = await ask(binary, "finding_set", request)
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    @tool
    async def report(
        doc: str,
        format: str = "markdown",  # noqa: A002 - the name of the argument in the specification
        min_severity: str | None = None,
        profile: str | None = None,
    ) -> CallToolResult:
        """Give the report of a document: every current finding, in text order.

        The report lists the findings of each paragraph with their quoted
        words, then the checks that ran and that did not run, the waivers,
        the lexicon overrides, and the words with a register and who decided
        each one. It has the findings of each tier: those of the style rules,
        of each reading and each comparison, and of the checks of the
        coherence of the text for a profile, for each reading, and of the
        checks of the validity of the steps, for each reading with forms. The
        verdicts rest on the runs of proof files that a check of tier T4
        made: this tool runs no proof file, and it says so if a verdict waits
        for one. The other tools list 30 findings at most; the report lists
        all of them.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            format: `markdown` gives the report as text. `json` gives it as structured content.
                `argdown` gives no finding: the text is the argument map of each reading in
                Argdown syntax, for a review in another tool.
            min_severity: The lowest severity that the report shows: `error`, `warn` or
                `note`. Without this argument, the report shows every finding.
            profile: The name of the profile of the reader that tier T3 assumes:
                `specialist`, `layperson` or `sceptic`. Without this argument, the
                profile is `specialist`.

        """
        async with writing:
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "readings": store.load_readings(workspace, doc),
                "intent": store.load_intent(workspace, doc),
                "profile": store.load_profile(chosen.profiles, profile or DEFAULT_PROFILE),
                "proofs": stored_runs(chosen, doc),
                "sources": store.load_sources(workspace),
                "doc": doc,
                "format": format,
                "min_severity": min_severity,
            }
            response = await ask(binary, "report", request)
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    @tool
    async def diff(doc: str, a: str, b: str, kinds: list[str] | None = None) -> CallToolResult:
        """Compare the readings of two readers, or the intent sheet and the reading of a reader.

        The comparison shows where two readers take the text in different
        ways, and where a reader does not take the text as the author wants.
        The result has the agreement for each kind of item: the answers to
        the obligations (`REF`, `CONN`, `ATTR`, `QUEST`, `SCOPE`, `MODAL`),
        the units, the steps of the argument maps and the thesis. Each
        contested item is a finding of the check `DIFF-<KIND>` with what each
        side says: the sides do not agree, or a reader gave a live
        alternative. Read the words of each finding, and then record a
        decision with `finding_set`: `reading-error` if a reading is wrong,
        or revise the text.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            a: A side: the name of a reader with a reading, for example `b1`, or `intent`
                for the intent sheet of the author.
            b: The other side: the name of a reader with a reading. With the same name as
                `a`, the result has the live alternatives of this one reading.
            kinds: The kinds of items, for example `["REF", "THESIS"]`: `REF`, `CONN`,
                `ATTR`, `QUEST`, `SCOPE`, `MODAL`, `UNIT`, `STEP`, `THESIS`, and `STANCE`,
                `PROM`, `BACK`, `QUANT`, `NEGC`, `TERM`, `DEF`, `CMP`, `EX`, `QUOTE`, `CITE`,
                `RANGE` for answers with a live alternative. Without this argument, the
                comparison has each kind.

        """
        async with writing:
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "readings": store.load_readings(workspace, doc),
                "intent": store.load_intent(workspace, doc),
                "a": a,
                "b": b,
                "kinds": cast("JSON", kinds),
            }
            response = await ask(binary, "diff", request)
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    @tool
    async def check(  # noqa: PLR0913, PLR0917 - the arguments of the tool
        doc: str,
        reader: str,
        tiers: list[str],
        profile: str | None = None,
        steps: list[str] | None = None,
        budget: float | None = None,
    ) -> CallToolResult:
        """Run the checks of some tiers on the reading of a reader.

        Tier T4 checks the validity of the steps that the text presents as
        necessary: each step of the argument map with the mode `deductive`.
        It reads the forms of the propositions, which `reading_put` takes,
        and it gives each such step a verdict: `valid`, `invalid` with a
        countermodel, or `unknown`. A finding says that a step is not valid,
        with a situation in which its premises are true and its conclusion
        is false; that a live alternative of a form changes the verdict of a
        step; that a step is valid only with one symbol for two symbols that
        the reading gives to one word; that a restatement says more or
        less than the unit that it restates; that the premises of a step are
        inconsistent; that the
        conclusion of a valid step does not
        need a premise, that it repeats a premise, that valid steps form a
        circle, or why a step has no verdict. The result has each form in
        words, for a review by a reader who did not write the forms: the
        section `reviews` of `reading_put` takes the answers of this reader,
        and an answer other than `same` is a finding. The tier says too if one
        situation makes each commitment of the author true: if none does,
        tier T3 has a finding of `READ-COMMIT-CLASH`. A step can need
        a proof that Lean checks: the server runs Lean on the proof file of
        the step, with a limit of time, and keeps the record of the run with
        the document, so a later check does not run it again.

        Tier T3 checks the coherence of the text for a reader with a profile.
        The checks go through the units of the reading as a reader does, and
        they read what this reader has at each place: `reader_state` shows
        it. This build has the checks of the technical terms: a term with no
        definition, a definition after the first use, definitions that form a
        circle, and two definitions of one term. It has the checks of the
        references and the pointers too: a reference to a chain with no
        earlier mention, a promise that no unit delivers, a back reference
        that points at nothing, and a question with no answer. It has the
        checks of the claims: a claim of the author with no ground, for a
        profile that does not accept the word of the author; a claim with no
        role in the argument map; and a reading that names no thesis. It has
        the checks of the inferences: a step that no connective signals, a
        connective with no premise, and a premise after its conclusion. It
        has the checks of the suppositions: a supposition from which the text
        draws no conclusion, and a proposition that the author asserts
        outside its supposition. It has the checks of the dialectic: an
        objection with no reply, a reported view with no clear side of the
        author, and a proposition that the author asserts and denies. It has
        the checks of the schemes: a step that does not have the form of its
        scheme, and a scheme with a slot that no premise fills. It has the
        checks of the support of the steps: a critical question that the
        reader raises, a step with thin support, and an argument on the word
        of the author only. It has the check of the thesis: a thesis that the
        text does not establish for the reader of the profile, under the
        attacks of the map or with the critical questions of the reader. A
        note lists the background terms of the profile
        that the text needs. The result has the labels of the steps of the
        map too: each step is `in`, `out` or `undecided` under the attacks of
        the map, and with the critical questions that the reader raises. An
        obligation with no answer blocks the tier for its paragraph: the
        result names each such paragraph and has no finding at its words. Give the answers with
        `reading_put` first. Read the words of each finding, and then record
        a decision with `finding_set`, or revise the text. The result lists
        30 findings at most and counts all of them.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            reader: The name of the reader whose reading the checks read, for example `b1`.
            tiers: The tiers of the checks: `["T3"]`, `["T4"]` or `["T3", "T4"]`.
            profile: The name of the profile of the assumed reader: `specialist`,
                `layperson` or `sceptic`. Without this argument, the profile is
                `specialist`.
            steps: For tier T4, the ids of the steps whose proofs the server runs, for
                example `["s2"]`. Without this argument, the server runs each proof
                that an answer of the tier waits for. The verdicts and the findings
                of the result do not depend on this argument.
            budget: For tier T4, the number of seconds that Lean has for the proof of
                one step: more than 0, and 600 at most. Without this argument, a
                proof has 20 seconds.

        """
        seconds = prover.BUDGET if budget is None else budget
        if not 0 < seconds <= MAX_BUDGET:
            message = (
                "The argument budget must be a number of seconds: more than 0, and "
                f"{MAX_BUDGET:g} at most."
            )
            raise ToolError(message)
        async with writing:
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "readings": store.load_readings(workspace, doc),
                "reader": reader,
                "tiers": cast("JSON", tiers),
                "profile": store.load_profile(chosen.profiles, profile or DEFAULT_PROFILE),
                "steps": cast("JSON", steps),
            }

            async def asked() -> dict[str, JSON]:
                """Ask the executable, with the runs of proof files that the document has."""
                proofs = store.load_proofs(workspace, doc, version=VERSION, budget=seconds)
                return await ask(binary, "check", request | {"proofs": proofs})

            response = await asked()
            for _ in range(PROOF_ROUNDS):
                files = cast("Sequence[Mapping[str, JSON]]", response.get("prove", []))
                if not files or not await run_proofs(context, doc, files, seconds):
                    break
                response = await asked()
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    return [style_check, finding_set, report, diff, check]


def syntax_tools(context: Context) -> list[Tool]:
    """Return the tools of the syntax layer: an annotation of a reader, and one of the parser."""
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def syntax_put(doc: str, para: str, reader: str, conllu: str) -> CallToolResult:
        """Give the syntax annotation of one paragraph, and get the result of its validation.

        Annotate the words of the paragraph as a treebank of Universal
        Dependencies does. Get the words from the tool `words`, and give one
        row to each word, with its form exactly as it is there. The result
        says if the annotation is accepted. An annotation with an error is not
        stored: correct the rows that the findings name, and send the whole
        annotation again. An accepted annotation replaces the earlier
        annotation of the paragraph by the same reader. Its warnings and its
        notes are findings of the document. The result also has the obligations
        that the annotation adds: a unit for the head of each clause, and the
        question of a narrow form, such as `that`, to which the annotation
        gives a listed part of speech.

        Args:
            doc: The handle of the last version of the document, for example `essay-3f9a@v001`.
            para: The id of the paragraph, for example `p01`.
            reader: The name of the reader who made the annotation, for example `s1`:
                lower-case letters, digits and hyphens, with a letter first. The word
                `intent` is no name of a reader.
            conllu: The annotation as CoNLL-U text. A row has ten columns with a tab
                between each two of them: ID, FORM, LEMMA, UPOS, XPOS, FEATS, HEAD,
                DEPREL, DEPS, MISC. A blank line ends a sentence, and the ids start
                again at 1 in each sentence. The head 0 is the root. A range line such
                as `2-3` gives the form of a token of two words. The column MISC can
                give a second analysis: `Alt=<head>:<relation>:<live|remote>`.

        """
        async with writing:
            store.require_last_version(workspace, doc)
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "para": para,
                "reader": reader,
                "conllu": conllu,
            }
            response = await ask(binary, "syntax_put", request)
            if "annotation" in response:
                store.save_annotation(
                    workspace, doc, cast("Mapping[str, JSON]", response["annotation"])
                )
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    @tool
    async def syntax_parse(doc: str, para: str, reader: str = "parser") -> CallToolResult:
        """Run the parser of the server on one paragraph, and store its rows as an annotation.

        The parser is a statistical parser of Universal Dependencies. It is
        an optional part: the server has one only if the environment variable
        `BAROCO_PARSER` holds its command. The parser gets the words of the
        paragraph, in its provisional sentences. Its rows are validated as
        the rows of `syntax_put` are, and the result is the result of
        `syntax_put` for them. The parser is a reader of the syntax layer
        with its own name. A word to which the parser and another reader give
        two heads gets the finding `DIFF-ATTACH` in the results of
        `style_check`, `report` and `doc_status`.

        Args:
            doc: The handle of the last version of the document, for example `essay-3f9a@v001`.
            para: The id of the paragraph, for example `p02`.
            reader: The name of the parser as a reader. Without this argument, the name is
                `parser`.

        """
        if not chosen.parser:
            message = (
                "The server has no parser. Set the environment variable BAROCO_PARSER to the "
                "command of a parser of Universal Dependencies that reads CoNLL-U text, and "
                "start the server again."
            )
            raise ToolError(message)
        async with writing:
            store.require_last_version(workspace, doc)
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "para": para,
                "reader": reader,
            }
            words = await ask(binary, "syntax_parse", request)
            try:
                output = await parser.parse(chosen.parser, cast("str", words["parse"]))
            except parser.ParserError as error:
                raise ToolError(str(error)) from error
            response = await ask(binary, "syntax_parse", request | {"parsed": output})
            if "annotation" in response:
                store.save_annotation(
                    workspace, doc, cast("Mapping[str, JSON]", response["annotation"])
                )
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    return [syntax_put, syntax_parse]


def reader_tools(context: Context) -> list[Tool]:
    """Return the tools of a reader.

    These are the blind packet, the tool that takes the reading of a reader,
    and the tool that takes the intent sheet of the author.
    """
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def blind_packet(
        doc: str,
        paras: list[str] | None = None,
        level: str = "words",
        reader: str | None = None,
    ) -> CallToolResult:
        """Give a blind reader what it may see of a document, and nothing else.

        The packet is a text. It has the record of the reader, the protocol
        of a blind reader, and the text from the start of the document to the
        last paragraph that the reader reads. Each paragraph that the reader
        reads has its word table and its obligations. The packet never has
        the intent sheet, another reading, a finding, an earlier version or
        the path of a file. The first call gives a new reader its name and
        its record: give the record to `reading_put`. The packet names the
        later paragraphs of the document. To get them, call the tool again
        with the name of the reader and their ids.

        Args:
            doc: The handle of the last version of the document, for example `essay-3f9a@v001`.
            paras: The ids of the paragraphs that the reader reads, for example
                `["p03", "p04"]`. Without this argument, the reader reads the first
                paragraphs of the document: about 500 words.
            level: `words` gives the text, the word tables and the obligations. `syntax`
                also gives the rows of the syntax annotations.
            reader: The name of the reader that an earlier packet gave, for example `b1`.
                Without this argument, the packet is for a new reader.

        """
        async with writing:
            store.require_last_version(workspace, doc)
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "syntax": store.load_annotations(workspace, doc),
                "readers": store.load_readers(workspace, doc),
                "paras": paras,
                "level": level,
                "reader": reader,
            }
            response = await ask(binary, "blind_packet", request)
            if "reading" in response:
                store.save_reading(workspace, doc, cast("Mapping[str, JSON]", response["reading"]))
        return result(response)

    @tool
    async def reading_put(  # noqa: PLR0913 - the sections of a reading
        doc: str,
        reader: dict[str, str | list[str]],
        *,
        chains: list[dict[str, object]] | None = None,
        units: list[dict[str, object]] | None = None,
        answers: dict[str, dict[str, object]] | None = None,
        map: dict[str, object] | None = None,  # noqa: A002 - the name in the specification
        forms: dict[str, object] | None = None,
        gist: dict[str, object] | None = None,
        reviews: dict[str, dict[str, dict[str, object]]] | None = None,
        remove: list[str] | None = None,
    ) -> CallToolResult:
        """Give sections of a reading of the text, and get the result of its validation.

        A reading says what a reader takes the text to say: chains of the
        things that the text refers to, units of the discourse, an answer to
        each obligation, an argument map, the forms of the propositions of
        the map, a gist, and reviews of the forms of another reader. Get the
        obligations
        from the tool `obligations`. Send the sections in one call or in more
        calls: the server merges them into the stored reading of the reader
        by id. A chain, a unit, an answer or an item of the map takes the
        place of the stored item with its id. The result says if the reading
        is accepted. A reading with an error is not stored: correct what the
        findings name, and send the sections again. The result of an accepted
        reading has the numbers of the obligations and the first obligations
        that are still open.

        Args:
            doc: The handle of the last version of the document, for example `essay-3f9a@v001`.
            reader: The record of the reader: `id` (a name, for example `b1`), `role`
                (`blind`, `author`, `syntax`, `formaliser`, `parser` or `human`),
                `independence` (`fresh`, `shared` or `tool`) and `saw` (a list of
                `text`, `words`, `syntax`, `intent`, `readings`, `findings`,
                `versions`, `files`).
            chains: Chains: `id`, `label`, `kind` (`person`, `group`, `object`, `place`,
                `event`, `abstract`, `claim`, `text` or `other`) and `mentions`, each
                `{"para": "p01", "span": [16, 17]}`.
            units: Units: `id`, `para`, `span`, `force` (for example `assert`,
                `suppose`, `question`, `report`), `holder` (`author`, `reader`,
                `hypothetical`, `common`, or the id of an opponent or a source) and
                `ctx` (`root`, or the id of the supposition that is open). A unit
                with the force `report` also has `endorse`. A unit can name the
                propositions of the map that it expresses, in `props`.
            answers: Answers: for the id of an obligation, the answer of the form of
                its kind, or `{"na": "<reason>"}`. For example
                `{"O:p01:REF:21": {"type": "bound", "ante": {"para": "p01", "span": [16, 17]}}}`.
            map: The argument map: `props` (for the id of a proposition, its `gloss`
                and its `kind`), `steps` (each with `id`, `prems`, `concl`, `mode`,
                `marker` and `ctx`, and if the reader gives them the `scheme` of the
                step, the `slots` of its premises and the critical questions of the
                scheme that the reader raises in `raised`), `attacks` (each with `id`, `src`,
                `tgt`, `how` and, for an attack that undermines, `on`) and `thesis` (the id of a
                proposition). The marker of a step is the id of the obligation that
                the reading answers with an inference, or `null` for a step that the
                text does not signal. For example
                `{"props": {"P1": {"gloss": "Each event has some cause."}}, "thesis": "P1"}`.
            forms: The forms of the propositions: `sig` (the signature: for the symbol
                of a predicate in `preds`, its `arity` and the template `say`; for the
                symbol of a constant in `consts`, its words `say`; for the name of a
                modality in `modals`, its frame condition `frame` (`K`, `T`, `S4`,
                `S5` or `KD45`) and the templates `box` and `dia`) and `props` (for
                the id of a proposition, its `form` as text, and if the reader gives
                them its `alts`, its `liberties` and its lexical map `lex`; or
                `"form": null` with a `reason`), and `bridges` (for the id of a step,
                the forms of the premises that the text does not state and that the
                step needs). For example
                `{"sig": {"preds": {"Rain": {"arity": 0, "say": "it rains"}}},
                "props": {"P1": {"form": "Rain", "lex": [{"sym": "Rain", "para": "p01",
                "span": [1, 2]}]}}}`. The section "Readings" of the usage text has the
                language of the forms.
            gist: The gist: `thesis` (the id of a unit, or `null`), `supports` and
                `unargued` (lists of ids of units).
            reviews: The answers of the round-trip review of the forms of another
                reader: for the name of this reader and the id of a proposition,
                `say` (the form in words, as `check` with the tier T4 gave it),
                `answer` (`same`, `more`, `less` or `different`: what the form says,
                next to the words of the text) and `note` (optional). For example
                `{"b1": {"P1": {"say": "for each thing x: x works", "answer": "more"}}}`.
            remove: The ids of stored chains, units and items of the map to remove, and
                the ids of obligations whose stored answers to remove. The stored form
                of a proposition goes with the proposition, and the stored bridge
                premises of a step go with the step.

        """
        async with writing:
            store.require_last_version(workspace, doc)
            name = reader.get("id")
            stored = (
                store.load_reading(workspace, doc, str(name))
                if store.is_reader_name(name)
                else None
            )
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "log": store.load_log(workspace, doc),
                "syntax": store.load_annotations(workspace, doc),
                "reading": stored,
                "reader": cast("JSON", reader),
                "chains": cast("JSON", chains),
                "units": cast("JSON", units),
                "answers": cast("JSON", answers),
                "map": cast("JSON", map),
                "forms": cast("JSON", forms),
                "gist": cast("JSON", gist),
                "reviews": cast("JSON", reviews),
                "remove": cast("JSON", remove),
            }
            response = await ask(binary, "reading_put", request)
            if "reading" in response:
                store.save_reading(workspace, doc, cast("Mapping[str, JSON]", response["reading"]))
            store.append_log(workspace, doc, cast("list[JSON]", response["append"]))
        return result(response)

    @tool
    async def intent_put(  # noqa: PLR0913 - the parts of an intent sheet
        doc: str,
        *,
        thesis: dict[str, object] | None = None,
        claims: list[dict[str, object]] | None = None,
        referents: dict[str, dict[str, object]] | None = None,
        opponents: list[dict[str, object]] | None = None,
        terms: dict[str, str] | None = None,
    ) -> CallToolResult:
        """Give the intent sheet of the author, and get the result of its validation.

        The sheet says what the text is to say: the thesis, the claims and
        what supports each of them, what some words refer to, the opponents
        whose views the text gives, and the senses of terms. Each part is
        optional. The sheet of a call is the whole sheet: it takes the place
        of the stored sheet. A sheet with an error is not stored: correct
        what the findings name, and send the sheet again. Only the side of
        the author calls this tool. A blind reader never sees the sheet.

        Args:
            doc: The handle of the last version of the document, for example `essay-3f9a@v001`.
            thesis: The thesis: `gloss` (the thesis in the words of the author) and `at`
                (the words of the text that state it, for example
                `{"para": "p07", "span": [0, 14]}`, or `null`).
            claims: The claims: `gloss`, and optionally `id`, `at` and `supported_by`
                (the ids of the claims of the sheet that support this claim).
            referents: What some words refer to: for the id of an obligation of the kind
                `REF`, the words of the antecedent. For example
                `{"O:p03:REF:21": {"para": "p03", "span": [4, 6]}}`.
            opponents: The opponents whose views the text gives: `id` (for example
                `humean`) and `paras` (the paragraphs that give the view).
            terms: The senses of terms: for a term in lower case, a note. For example
                `{"supervenience": "defined in p02"}`.

        """
        async with writing:
            store.require_last_version(workspace, doc)
            request = {
                **store.load_version(workspace, doc),
                "lexicon": store.load_lexicon(chosen.lexicon, workspace),
                "syntax": store.load_annotations(workspace, doc),
                "intent": store.load_intent(workspace, doc),
                "thesis": cast("JSON", thesis),
                "claims": cast("JSON", claims),
                "referents": cast("JSON", referents),
                "opponents": cast("JSON", opponents),
                "terms": cast("JSON", terms),
            }
            response = await ask(binary, "intent_put", request)
            if "intent" in response:
                store.save_intent(workspace, doc, cast("Mapping[str, JSON]", response["intent"]))
        return result(response)

    return [blind_packet, reading_put, intent_put]


def certificate_request(chosen: Settings, doc: str, reader: str) -> dict[str, JSON]:
    """Return the request of `certify` for the reading of a reader of a version.

    The request has the files of the version, the documents of the lexicon,
    the runs of the proof files of the document, and the documents of each
    profile of the directory of the profiles.

    Raises:
        store.StoreError: The workspace has no such version, or a file has a fault.

    """
    workspace = chosen.workspace
    return {
        "doc": doc,
        **store.load_version(workspace, doc),
        "lexicon": store.load_lexicon(chosen.lexicon, workspace),
        "syntax": store.load_annotations(workspace, doc),
        "readings": store.load_readings(workspace, doc),
        "reader": reader,
        "proofs": stored_runs(chosen, doc),
        "profiles": cast("JSON", store.load_profiles(chosen.profiles)),
    }


def save_certificate(
    chosen: Settings, request: Mapping[str, JSON], response: Mapping[str, JSON]
) -> Path:
    """Write the certificate file of a response of `certify`, and return its path.

    The directory of the certificate gets the file, the record of its job,
    and the documents of the lexicon and of the profiles of the request.
    """
    return store.save_certificate(
        chosen.workspace,
        str(request["doc"]),
        str(response["cert"]),
        cast("Mapping[str, JSON]", request["lexicon"]),
        cast("Sequence[JSON]", request["profiles"]),
        record=response["job_record"],
    )


def certificate_tools(context: Context) -> list[Tool]:
    """Return the tools of the certificate of a document."""
    chosen, writing, jobs = context.settings, context.writing, context.jobs
    binary, workspace = chosen.binary, chosen.workspace

    async def state_of(job: str) -> dict[str, JSON]:
        """Ask the executable for the state of a job, and keep the certificate if it has one."""
        doc, record, run = store.load_job(workspace, job)
        request = {"job": job, "record": record, "run": run, "running": jobs.is_running(job)}
        response = await ask(binary, "job", request)
        certificate = response.get("certificate")
        if doc is not None and certificate is not None:
            store.save_certificate_record(workspace, doc, certificate)
        return response

    async def run_job(doc: str, job: str, path: Path, scope: anyio.CancelScope) -> None:
        """Run Lean on a certificate file, and keep the end of the run and the certificate.

        A later call of `certify` for the version stops the job: its scope is
        cancelled, and nothing of the job is kept.
        """
        with scope:
            async with context.lean:
                run = await prover.check_certificate(
                    chosen.project, path, command=chosen.lean, checker=chosen.checker
                )
            async with writing:
                del jobs.scopes[doc]
                store.save_run(workspace, doc, run.record())
                # A fault of the executable here is a fault of the next call of `job` too,
                # which reports it to the client.
                with contextlib.suppress(procs.Failed, procs.Rejected, store.StoreError):
                    await state_of(job)

    @tool
    async def certify(doc: str, reader: str) -> CallToolResult:
        """Write the certificate file of a version for a reading, and start Lean on it.

        A certificate is a Lean file that states the result of each check as
        a theorem: the blocks fit the source, the obligations and what the
        reading does with them, the style rules of each pack that fail, the
        verdict of each step that the text presents as necessary, the labels
        of the steps, and the findings of the coherence checks for each
        profile. A theorem states the result as it is, so a certificate is no
        sign of a text with no fault. Lean checks the file with its kernel,
        which can take minutes. So this tool returns at once with the handle
        of a job: call `job` with the handle for the result.

        Call `check` with the tier `T4` before this tool: a step that needs a
        proof has its verdict from that check, and a step with no verdict has
        no theorem. The result names each theorem with what it states, and
        each step with no theorem. A second call for the version replaces its
        certificate, and stops a job of the version that still runs.

        Args:
            doc: The handle of a version of a document, for example `essay-3f9a@v001`.
            reader: The name of the reader whose reading the certificate is for, for
                example `b1`. The reading must have no fault of its form.

        """
        async with writing:
            request = certificate_request(chosen, doc, reader)
            response = await ask(binary, "certify", request)
            if jobs.group is None:
                message = "The server does not run, so it cannot start a job. Start the server."
                raise ToolError(message)
            path = save_certificate(chosen, request, response)
            before = jobs.scopes.get(doc)
            if before is not None:
                before[1].cancel()
            scope = anyio.CancelScope()
            jobs.scopes[doc] = (str(response["job"]), scope)
            jobs.group.start_soon(run_job, doc, str(response["job"]), path, scope)
        return result(response)

    @tool
    async def job(job: str) -> CallToolResult:
        """Give the state of a job: the run of Lean on the certificate file of a version.

        The state is `running` while Lean checks the file: call the tool
        again later. It is `certified` if Lean accepted the file and each
        theorem is proved with the three permitted axioms only. It is
        `failed` if Lean did not accept the file or a theorem is not proved:
        the text names the state of each theorem and the start of the output
        of Lean. It is `stopped` if the run used its time, and `lost` if the
        server stopped before the end of the run: call `certify` again.

        When the run ended, the result has the certificate of the document:
        the versions of the executable and of Lean, the hashes of the source,
        the reading and the lexicon, each theorem with its state and its
        axioms, and the time of the run. The server keeps it in the file
        `cert/certificate.json` of the version, next to the file
        `cert/Cert.lean`.

        Args:
            job: The handle of a job, as `certify` gave it, for example
                `essay-3f9a@v001#1a2b3c4d`.

        """
        async with writing:
            return result(await state_of(job))

    return [certify, job]


def build_server(chosen: Settings) -> MCPServer:
    """Return the server for some settings."""
    context = Context(settings=chosen, writing=anyio.Lock(), lean=anyio.Lock(), jobs=Jobs())

    @contextlib.asynccontextmanager
    async def running(_server: MCPServer) -> AsyncGenerator[None]:
        """Keep the task group of the jobs while the server runs, and stop each job after."""
        async with anyio.create_task_group() as group:
            context.jobs.group = group
            try:
                yield
            finally:
                context.jobs.group = None
                group.cancel_scope.cancel()

    server = MCPServer(
        name="baroco",
        version=version("baroco-mcp"),
        instructions=INSTRUCTIONS,
        middleware=[call_logger(chosen.workspace)],
        lifespan=running,
    )
    made = [
        *document_tools(context),
        *reading_tools(context),
        *lexicon_tools(context),
        *finding_tools(context),
        *syntax_tools(context),
        *reader_tools(context),
        *certificate_tools(context),
    ]
    tools = {made_tool.__name__: made_tool for made_tool in made}
    for name in TOOLS:
        server.add_tool(tools[name])
    return server


def main() -> None:
    """Run the server on standard input and standard output."""
    build_server(settings(os.environ, Path.cwd())).run("stdio")
