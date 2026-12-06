"""MCP server for baroco.

Every tool is the `baroco` subcommand of the same name. A tool reads from the workspace
what the subcommand needs, sends one request, and stores in the workspace what the response
returns for it:

* `records`: layer records;
* `append`: new records of the findings log;
* `local`: the local lexicon;
* `annotation`: the syntax annotation of a paragraph;
* `annotations`: the syntax annotations of a new version;
* `reading`: a reader's reading record;
* `readings`: the reading records of a new version;
* `intent`: the intent sheet record;
* `cert` and `job_record`: the certificate file and the record of its job.

The tool result is the `text` field, for the reader, plus the response as structured
content, minus these fields and minus `prove` and `parse`, which only the server reads. A
tool error carries text that says how to correct the input.

A tool that reads the workspace and then writes to it holds a lock, so two calls cannot
give the same id to two findings.

The tools fall into seven groups: those that create a version of a document or register a
source text, those that only read, the lexicon tool, those that produce findings and record
decisions about them, the syntax tools, the reader tools (the blind packet, the tools that
accept a reader's layers, and the tool that accepts the author's intent sheet), and the
certificate tools.

Lean runs as a child of the server, to prove a step and to check a version's certificate
file. The server runs one Lean job at a time. Lean's run on a certificate file is a job
that outlives the `certify` call; the `job` tool reports its state. When the server stops,
it stops every job.

A coherence check assumes a reader. The server reads that reader's profile by name from the
repository's `profiles/` directory and passes the document to the subcommand. A tool with
an optional profile uses `specialist` when the caller names none.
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
"""Root of the repository, which contains the executable and the Lean library."""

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
"""Tool names, in the fixed order of the tool list."""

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
"""Response fields meant for the workspace or the server, not for the client."""

VERSION = version("baroco-mcp")
"""Version of this server. A proof-file run records the version of the server that made
it."""

PROOF_ROUNDS = 4
"""Maximum number of times one check runs the proof files its verdicts wait for. A step
waits for at most two files, one after the other."""

MAX_BUDGET = 600.0
"""Maximum number of seconds a caller can give to the proof of one step."""

CALL_SECONDS = 60.0
"""Time limit, in seconds, for one call of the executable."""

DEFAULT_PROFILE = "specialist"
"""Profile of the assumed reader when the caller names none."""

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
    """Directory of the base lexicon and the house lexicon."""
    profiles: Path
    """Directory of the profiles of assumed readers."""
    project: Path
    """Directory of the library's Lean project, in which Lean runs on proof files."""
    lean: tuple[str, ...]
    """Command that runs Lean on a file against the project's library."""
    checker: tuple[str, ...]
    """Command of the kernel checker that replays a certificate file."""
    parser: tuple[str, ...]
    """Command of the Universal Dependencies parser; empty if the server has no parser."""


def settings(environ: Mapping[str, str], start: Path) -> Settings:
    """Return the settings for a server started in the directory `start`."""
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
    """Turn a function into a tool whose expected errors become tool errors.

    The expected errors are a rejected request, a fault of the executable and a fault of the
    workspace. The tool error carries the error's text, which says how to correct the call.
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
        procs.Failed: The executable failed to return a response.

    """
    request = {name: value for name, value in arguments.items() if value is not None}
    return await procs.call(binary, subcommand, request, timeout=CALL_SECONDS)


async def run_proofs(
    context: "Context", doc: str, files: Sequence[Mapping[str, JSON]], budget: float
) -> bool:
    """Run Lean on some proof files, one at a time, and store the record of each run.

    `files` are the proof files in the `prove` field of a `check` response, and `budget` is
    the number of seconds each run has. Each run waits until no other Lean run of the server
    is in progress. The result is `False` if Lean cannot start, in which case the remaining
    files are skipped.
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
    """Return the tool result for a subcommand response.

    The `text` field becomes the text for the reader. The response without the `STORED`
    fields, which are for the workspace or the server, becomes the structured content.
    """
    text = TextContent(type="text", text=str(response.get("text", "")))
    structured = {name: value for name, value in response.items() if name not in STORED}
    return CallToolResult(content=[text], structured_content=structured)


async def read_draft(text: str | None, path: str | None, what: str = "draft") -> str:
    """Return a text that the caller gave either directly or as the path of a file.

    `what` names the text in error messages: a draft or a source.

    Raises:
        ToolError: The caller gave both or neither, or the file is not readable UTF-8 text.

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
    """Return the text of a tool result that is an error, or `None` for any other result."""
    wire: Mapping[str, Any] = result if isinstance(result, Mapping) else {}
    if not wire.get("isError"):
        return None
    return "\n".join(str(block.get("text", "")) for block in wire.get("content", []))


def call_logger(workspace: Path) -> ServerMiddleware[Any]:
    """Return a middleware that appends every tool call to the call log of `workspace`."""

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
"""A server tool: a function that the server exposes to clients."""


@dataclass(slots=True)
class Jobs:
    """The jobs of one server: its runs of Lean on certificate files."""

    group: TaskGroup | None = None
    """Task group of the jobs, while the server runs."""
    scopes: dict[str, tuple[str, anyio.CancelScope]] = field(
        default_factory=dict[str, tuple[str, anyio.CancelScope]]
    )
    """For each version handle: the handle of the version's running job, and the scope that
    stops it."""

    def is_running(self, job: str) -> bool:
        """Return whether the server is running Lean for a job, or is about to."""
        return any(name == job for name, _ in self.scopes.values())


@dataclass(frozen=True, slots=True)
class Context:
    """State that all tools of one server share."""

    settings: Settings
    writing: anyio.Lock
    """Lock held by a tool that reads the workspace and then writes to it."""
    lean: anyio.Lock
    """Lock held by every run of Lean, so the server runs one Lean job at a time."""
    jobs: Jobs
    """The runs of Lean on certificate files."""


def stored_runs(settings: Settings, doc: str) -> dict[str, JSON]:
    """Return the stored runs of a document's proof files, for a tool that runs no proof file.

    The runs are for the `proofs` field of a request. A run that hit its time limit with
    less than the default budget is left out, so that a tier T4 check runs its proof file
    again.
    """
    return store.load_proofs(settings.workspace, doc, version=VERSION, budget=prover.BUDGET)


def document_tools(context: Context) -> list[Tool]:
    """Return the tools that create a version of a document or register a source text."""
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def doc_open(
        text: str | None = None,
        path: str | None = None,
        title: str | None = None,
        packs: list[str] | None = None,
    ) -> CallToolResult:
        """Open a draft and return the handle of its first version.

        Give either the text of the draft or the path of a file that holds it, not both. The
        result contains the document handle (for example `essay-3f9a@v001`), the paragraphs
        with their ids and word counts, and the findings of the style rules that need only
        the words and the Markdown structure. Pass the handle to the other tools.

        Args:
            text: The text of the draft, in Markdown.
            path: Path of a UTF-8 file that holds the text of the draft.
            title: A title for the document. The document id is derived from it.
            packs: Style-rule packs to run: `tropes`, `clarity`, `format`, `estimative`,
                `scholarly`. Without this argument, every pack runs.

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
        """Create the next version of a document from its revised text.

        Give the handle of the document's latest version, and either the whole revised text
        or the path of its file, not both. The result contains the handle of the new
        version: use it in every later call. A paragraph carried over from the earlier
        version keeps its id and has the status `unchanged` or `changed`; a paragraph with
        the status `new` gets a new id. The result also names the removed paragraphs and
        lists the findings. A finding present in both versions keeps its id and its
        decision, and a finding marked `fixed` that is still in the text is open again. The
        new version keeps the syntax annotations of the paragraphs it carries over, and the
        result names the annotations that are now stale: a paragraph whose words changed
        needs a new annotation.

        Args:
            doc: Handle of the latest version of the document, for example `essay-3f9a@v001`.
            text: The revised text of the draft, in Markdown.
            path: Path of a UTF-8 file that holds the revised text.
            packs: Style-rule packs to run: `tropes`, `clarity`, `format`, `estimative`,
                `scholarly`. Without this argument, every pack runs.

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

        Give the source's citation key, and either its text or the path of a file that holds
        it, not both. The style rule `STY-Q02` then compares the words of each quotation with
        the text of the source that its citation names, as in
        `"the result is robust" [@smith2020, p. 4]`. The rule checks a quotation only if
        every source its citations name has a registered text. All documents in the
        workspace share the source texts, and a later text for a source replaces the earlier
        one. The result reports the number of words in the text.

        Args:
            key: Citation key of the source, for example `smith2020`.
            text: The text of the source, as plain text or Markdown.
            path: Path of a UTF-8 file that holds the text of the source.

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
        """Return baroco's usage text and protocol texts.

        Without a topic, the result lists the topics, the sections of each, and the
        recommended first call. With a topic, the result is the text of that topic; with a
        topic and a section, it is the text of that section only.

        Args:
            topic: Name of a topic, for example `usage`.
            section: Name of a section of the topic, for example `Readings`.

        """
        return result(await ask(binary, "guide", {"topic": topic, "section": section}))

    @tool
    async def doc_status(doc: str, profile: str | None = None) -> CallToolResult:
        """Report the progress of work on a document version, and which call to make next.

        The result shows the state of each paragraph's layers, the number of findings per
        tier with the number still open, and the tool to call next. A layer is `current`,
        `stale` or `absent`; a stale record describes a different text and takes no part in
        any check. The syntax layer has a state for each reader who gave an annotation. Tier
        T3 counts the coherence findings for a profile, and tier T4 counts the validity
        findings of the steps, for each reading with forms. The verdicts rest on the
        proof-file runs that a tier T4 check made: this tool runs no proof file, and names
        `check` as the next call if a proof file has no run. The call changes nothing in the
        workspace.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            profile: Name of the profile of the reader that tier T3 assumes: `specialist`,
                `layperson` or `sceptic`. Without this argument, the profile is
                `specialist`.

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
        """Return the word tables of some paragraphs of a document.

        Each line of a table holds the number of a word in its paragraph, a tab, and the
        word. Annotations refer to words by this number. The first word of a paragraph is
        number 0.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            paras: Ids of the paragraphs, for example `["p01", "p02"]`.

        """
        request = {**store.load_version(workspace, doc), "paras": paras}
        return result(await ask(binary, "words", request))

    @tool
    async def obligations(
        doc: str, paras: list[str] | None = None, kinds: list[str] | None = None
    ) -> CallToolResult:
        """Return the obligations of a document: the questions a reading of the text answers.

        Obligations come from the sentences and from the lexicon's trigger forms. Every
        sentence raises a `UNIT`, plus a `QUEST` if it ends with a question mark. A pronoun
        raises a `REF`, a connective a `CONN`, a reporting verb an `ATTR`, a word of
        assurance a `STANCE`, a forward reference a `PROM` and a back reference a `BACK`. A
        modal word raises a `MODAL`, a quantifier a `QUANT`, a sentence with two
        scope-bearing words a `SCOPE`, a negation followed by a correction a `NEGC`, `from`
        followed by `to` a `RANGE`, a comparative with no `than` after it a `CMP`, a form
        that introduces an example an `EX`, and the first use of a technical term a `TERM`.
        In a paragraph with a syntax annotation, a singular noun phrase with the determiner
        `the` and no earlier mention raises a `DEF`, and the head of every clause also
        raises a `UNIT`. A quotation raises a `QUOTE`, and a sentence with a citation raises
        a `CITE`. Each obligation has an id, its words as a span of word numbers, and its
        question. The result also counts the places where a narrow form, such as `that`,
        raised no obligation. The call changes nothing in the workspace.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            paras: Ids of the paragraphs, for example `["p01", "p02"]`. Without this
                argument, the result covers every paragraph.
            kinds: Kinds of obligation, for example `["REF", "CONN"]`. Without this
                argument, the result covers every kind.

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
        """Return a reader's state after a given unit of a reading.

        A reader takes in a text from its first unit to its last. The state records what the
        reader holds after a unit: the terms the text has defined, the chains it has
        introduced, each holder's commitments with their grounds, the open suppositions, the
        questions not yet answered, the promises not yet kept, and the objections the author
        has not yet replied to. The result also shows what the unit added to the state and
        what it removed. Each commitment says whether the profile accepts its ground as
        support. Use this tool to see what a reader holds at a point in the text, for
        example at the unit of a finding. The call changes nothing in the workspace.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            reader: Name of the reader whose reading supplies the units, for example `b1`.
            profile: Name of the profile of the assumed reader: `specialist`, `layperson` or
                `sceptic`.
            at: Id of a unit of the reading, for example `u3`. The last unit of the reading
                gives the state at the end of the text.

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
    """Return the lexicon tool, which reads the lexicon and, in one operation, writes to it."""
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
        """Show the lexicon, list words nobody has classified, or record lexicon decisions.

        The lexicon is the base lexicon, the owner's house lexicon and the workspace's local
        lexicon, merged in that order. A style-rule finding names the class of its word, for
        example `class stock`.

        Args:
            op: The operation. `get` returns every class with its members, the register of
                every word that has one, the senses of every term that has them, and the
                members that a lexicon document drops from a class. `audit` lists the words
                of a document that are not in the list of common words and have no
                register: each of them needs one. With syntax annotations, `audit` also
                lists the verbs with no decision on the class `animate` and the nouns that
                look like nominalisations with no decision on the class `nominal`. `put`
                records a reader's decisions in the workspace's local lexicon: registers,
                class members, and the senses of technical terms.
            cls: With `get`: the name of one class, for example `stock`. The result then
                covers that class only, and its text lists the members.
            doc: With `audit`, and only with `audit`: handle of a document version, for
                example `essay-3f9a@v001`.
            entries: With `put`: the decisions, for example
                `{"register": {"supervenience": "technical", "hume": "proper"}}`. A word
                is in lower case, and a register is `technical` (a term of a field),
                `proper` (a proper name), `rare` (an uncommon word that is not a term) or
                `plain`. The field `cls` adds members to classes, for example
                `{"cls": {"animate": ["argue"], "nominal": ["payment"]}}`: a member is a
                lower-case word, or a lemma and a part of speech such as `lead/VERB`. The
                field `sense` lists the senses of a technical term that the text uses in
                more than one sense, for example
                `{"sense": {"cause": ["efficient", "final"]}}`: every use of the term then
                gets a question about its sense.
            reader: With `put`: the name of the reader who made the decisions, for example
                `b1` or `owner`.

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
    """Return the tools that produce findings and record decisions about them."""
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def style_check(
        doc: str, packs: list[str] | None = None, paras: list[str] | None = None
    ) -> CallToolResult:
        """Run the style rules on a document.

        The result contains the findings, each with the words it points at, and the list of
        rules; a rule that did not run names the layer it needs. The rules use the
        document's syntax annotations where a reader gave them: the result names the
        annotation in force for each paragraph and lists each annotation's warnings and
        notes. Some rules also use the document's readings, and a finding that rests on a
        reading names its reader. The findings of the readings themselves are not included:
        `report` has them. The result lists at most 30 findings and counts them all.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            packs: Style-rule packs to run: `tropes`, `clarity`, `format`, `estimative`,
                `scholarly`. Without this argument, every pack runs.
            paras: Ids of paragraphs, for example `["p02"]`. With this argument, the result
                lists only the findings in these paragraphs.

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
        """Record the owner's decision about a finding.

        First read the words the finding quotes. If the reading is wrong, set
        `reading-error`. If the text was at fault and is now corrected, set `fixed`. To
        accept the finding as it stands, set `waived` and give a reason. `open` withdraws an
        earlier decision. The decision is appended to the findings log as a new record; no
        existing record changes.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            finding: Id of the finding, for example `F-0012`.
            status: `fixed`, `reading-error`, `waived` or `open`.
            reason: Reason for the decision. A waiver requires one.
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
        format: str = "markdown",  # noqa: A002 - the wire format names this argument
        min_severity: str | None = None,
        profile: str | None = None,
    ) -> CallToolResult:
        """Return the report of a document: every current finding, in text order.

        The report lists each paragraph's findings with their quoted words, then the checks
        that ran and those that did not, the waivers, the lexicon overrides, and the words
        with a register together with who decided each. It covers every tier: the findings
        of the style rules, of each reading and each comparison, of the coherence checks for
        a profile (for each reading), and of the validity checks of the steps (for each
        reading with forms). The verdicts rest on the proof-file runs that a tier T4 check
        made: this tool runs no proof file, and says so if a verdict is waiting for one. The
        other tools list at most 30 findings; the report lists all of them.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            format: `markdown` returns the report as text, and `json` as structured content.
                `argdown` returns no findings: the text is the argument map of each reading
                in Argdown syntax, for review in another tool.
            min_severity: Lowest severity to show: `error`, `warn` or `note`. Without this
                argument, the report shows every finding.
            profile: Name of the profile of the reader that tier T3 assumes: `specialist`,
                `layperson` or `sceptic`. Without this argument, the profile is
                `specialist`.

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
        """Compare the readings of two readers, or the intent sheet with a reader's reading.

        The comparison shows where two readers take the text differently, and where a reader
        does not take the text as the author intends. The result gives the agreement for
        each kind of item: the answers to obligations (`REF`, `CONN`, `ATTR`, `QUEST`,
        `SCOPE`, `MODAL`), the units, the steps of the argument maps, and the thesis. Every
        contested item is a finding of the check `DIFF-<KIND>` that shows what each side
        says: either the sides disagree, or a reader recorded a live alternative. Read the
        words of each finding, then either record a decision with `finding_set`
        (`reading-error` if a reading is wrong) or revise the text.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            a: One side: the name of a reader with a reading, for example `b1`, or `intent`
                for the author's intent sheet.
            b: The other side: the name of a reader with a reading. If it is the same name
                as `a`, the result shows the live alternatives of that one reading.
            kinds: Kinds of item, for example `["REF", "THESIS"]`: `REF`, `CONN`, `ATTR`,
                `QUEST`, `SCOPE`, `MODAL`, `UNIT`, `STEP`, `THESIS`, and, for answers with a
                live alternative, `STANCE`, `PROM`, `BACK`, `QUANT`, `NEGC`, `TERM`, `DEF`,
                `CMP`, `EX`, `QUOTE`, `CITE`, `RANGE`. Without this argument, the comparison
                covers every kind.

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
    async def check(  # noqa: PLR0913, PLR0917 - every parameter is an argument of the tool
        doc: str,
        reader: str,
        tiers: list[str],
        profile: str | None = None,
        steps: list[str] | None = None,
        budget: float | None = None,
    ) -> CallToolResult:
        """Run the checks of tier T3, tier T4 or both on a reader's reading.

        Tier T4 checks the validity of the steps that the text presents as necessary: every
        step of the argument map with the mode `deductive`. It reads the forms of the
        propositions, which `reading_put` accepts, and gives each such step a verdict:
        `valid`, `invalid` with a countermodel, or `unknown`. Its findings report that:

        - a step is not valid, with a situation in which its premises are true and its
          conclusion is false;
        - a live alternative of a form changes the verdict of a step;
        - a step is valid only if one symbol stands for two symbols that the reading gives
          to one word;
        - a restatement says more or less than the unit it restates;
        - the premises of a step are inconsistent;
        - the conclusion of a valid step does not need one of its premises, or repeats one;
        - valid steps form a circle;
        - a step has no verdict, and why.

        The result renders every form in words, for review by a reader who did not write the
        forms: the `reviews` section of `reading_put` accepts that reader's answers, and any
        answer other than `same` is a finding. Tier T4 also reports whether one situation
        makes all the author's commitments true; if none does, tier T3 has a
        `READ-COMMIT-CLASH` finding. A step can need a proof that Lean checks: the server
        runs Lean on the step's proof file, with a time limit, and stores the record of the
        run with the document, so a later check does not run it again.

        Tier T3 checks the coherence of the text for a reader with a given profile. The
        checks go through the units of the reading as a reader does, and use what that
        reader holds at each point (`reader_state` shows it). They cover:

        - technical terms: a term with no definition, a definition after the first use,
          circular definitions, and two definitions of one term;
        - references and pointers: a reference to a chain with no earlier mention, a promise
          that no unit delivers, a back reference that points at nothing, and a question
          with no answer;
        - claims: an author's claim with no ground, for a profile that does not accept the
          author's word; a claim with no role in the argument map; and a reading that names
          no thesis;
        - inferences: a step that no connective signals, a connective with no premise, and a
          premise that comes after its conclusion;
        - suppositions: a supposition from which the text draws no conclusion, and a
          proposition that the author asserts outside its supposition;
        - dialectic: an objection with no reply, a reported view on which the author takes
          no clear side, and a proposition that the author both asserts and denies;
        - schemes: a step that does not have the form of its scheme, and a scheme with a
          slot that no premise fills;
        - support of steps: a critical question that the reader raises, a step with thin
          support, and an argument that rests only on the author's word;
        - the thesis: a thesis that the text does not establish for the profile's reader,
          under the attacks of the map or with the reader's critical questions.

        A note lists the profile's background terms that the text needs. The result also
        gives the labels of the map's steps: each step is `in`, `out` or `undecided` under
        the attacks of the map and the critical questions that the reader raises.

        An obligation with no answer blocks the checks for its paragraph: the result names
        every such paragraph and reports no finding at its words, so give the answers with
        `reading_put` first. Read the words of each finding, then record a decision with
        `finding_set` or revise the text. The result lists at most 30 findings and counts
        them all.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            reader: Name of the reader whose reading is checked, for example `b1`.
            tiers: Tiers to run: `["T3"]`, `["T4"]` or `["T3", "T4"]`.
            profile: Name of the profile of the assumed reader: `specialist`, `layperson` or
                `sceptic`. Without this argument, the profile is `specialist`.
            steps: For tier T4, ids of the steps whose proofs the server runs, for example
                `["s2"]`. Without this argument, the server runs every proof that a tier
                result waits for. Any other step that needs a proof stays `unknown` with the
                stage `pending`; nothing else in the result changes.
            budget: For tier T4, the number of seconds Lean has to prove one step: greater
                than 0 and at most 600. Without this argument, a proof has 20 seconds. A
                stored run that hit its time limit with a smaller budget runs again.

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
                """Call the executable with the document's stored proof-file runs."""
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
    """Return the syntax-layer tools: one accepts a reader's annotation, one runs the parser."""
    chosen, writing = context.settings, context.writing
    binary, workspace = chosen.binary, chosen.workspace

    @tool
    async def syntax_put(doc: str, para: str, reader: str, conllu: str) -> CallToolResult:
        """Submit the syntax annotation of one paragraph and return the result of validation.

        Annotate the paragraph's words as a Universal Dependencies treebank does. Get the
        words from the `words` tool, and give one row per word, with its form exactly as
        listed there. The result says whether the annotation is accepted. An annotation with
        an error is not stored: correct the rows that the findings name, and send the whole
        annotation again. An accepted annotation replaces the same reader's earlier
        annotation of the paragraph, and its warnings and notes become findings of the
        document. The result also lists the obligations that the annotation adds: a unit for
        the head of each clause, and the question of a narrow form, such as `that`, to which
        the annotation gives a listed part of speech.

        Args:
            doc: Handle of the latest version of the document, for example `essay-3f9a@v001`.
            para: Id of the paragraph, for example `p01`.
            reader: Name of the reader who made the annotation, for example `s1`: lower-case
                letters, digits and hyphens, starting with a letter. `intent` is not a valid
                reader name.
            conllu: The annotation as CoNLL-U text. A row has ten tab-separated columns: ID,
                FORM, LEMMA, UPOS, XPOS, FEATS, HEAD, DEPREL, DEPS, MISC. A blank line ends a
                sentence, and ids restart at 1 in each sentence. Head 0 is the root. A range
                line such as `2-3` gives the form of a token of two words. The MISC column
                can give a second analysis: `Alt=<head>:<relation>:<live|remote>`.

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
        """Run the server's parser on one paragraph and store its rows as an annotation.

        The parser is a statistical Universal Dependencies parser. It is optional: the
        server has one only if the environment variable `BAROCO_PARSER` holds its command.
        The parser receives the paragraph's words, split into provisional sentences. Its
        rows are validated as `syntax_put` validates rows, and the result is the
        `syntax_put` result for them. The parser is a reader of the syntax layer under its
        own name. A word to which the parser and another reader give different heads gets a
        `DIFF-ATTACH` finding in the results of `style_check`, `report` and `doc_status`.

        Args:
            doc: Handle of the latest version of the document, for example `essay-3f9a@v001`.
            para: Id of the paragraph, for example `p02`.
            reader: Reader name for the parser. Without this argument, the name is `parser`.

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
    """Return the reader tools.

    These are the blind packet, the tool that accepts a reader's reading, and the tool that
    accepts the author's intent sheet.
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
        """Return what a blind reader may see of a document, and nothing else.

        The packet is a text. It contains the reader's record, the protocol for a blind
        reader, and the text from the start of the document up to the last paragraph the
        reader reads. Every paragraph the reader reads comes with its word table and its
        obligations. The packet never contains the intent sheet, another reading, a finding,
        an earlier version or a file path. The first call gives a new reader its name and
        its record: pass the record to `reading_put`. The packet names the later paragraphs
        of the document; to get them, call this tool again with the reader's name and their
        ids.

        Args:
            doc: Handle of the latest version of the document, for example `essay-3f9a@v001`.
            paras: Ids of the paragraphs the reader reads, for example `["p03", "p04"]`.
                Without this argument, the reader reads the first paragraphs of the
                document: about 500 words.
            level: `words` returns the text, the word tables and the obligations; `syntax`
                also returns the rows of the syntax annotations.
            reader: Name of the reader that an earlier packet assigned, for example `b1`.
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
        map: dict[str, object] | None = None,  # noqa: A002 - the wire format names this argument
        forms: dict[str, object] | None = None,
        gist: dict[str, object] | None = None,
        reviews: dict[str, dict[str, dict[str, object]]] | None = None,
        remove: list[str] | None = None,
    ) -> CallToolResult:
        """Submit sections of a reading of the text and return the result of validation.

        A reading records what a reader takes the text to say: chains of the things the text
        refers to, units of the discourse, an answer to every obligation, an argument map,
        the forms of the map's propositions, a gist, and reviews of another reader's forms.
        Get the obligations from the `obligations` tool. Send the sections in one call or
        across several: the server merges them by id into the reader's stored reading, and
        a chain, unit, answer or map item replaces the stored item with the same id. The
        result says whether the reading is accepted. A reading with an error is not stored:
        correct what the findings name, and send the sections again. For an accepted
        reading, the result gives the obligation counts and the first obligations that are
        still open.

        Args:
            doc: Handle of the latest version of the document, for example `essay-3f9a@v001`.
            reader: The reader's record: `id` (a name, for example `b1`), `role` (`blind`,
                `author`, `syntax`, `formaliser`, `parser` or `human`), `independence`
                (`fresh`, `shared` or `tool`) and `saw` (a list drawn from `text`, `words`,
                `syntax`, `intent`, `readings`, `findings`, `versions`, `files`).
            chains: Chains, each with `id`, `label`, `kind` (`person`, `group`, `object`,
                `place`, `event`, `abstract`, `claim`, `text` or `other`) and `mentions`,
                each mention `{"para": "p01", "span": [16, 17]}`.
            units: Units, each with `id`, `para`, `span`, `force` (for example `assert`,
                `suppose`, `question`, `report`), `holder` (`author`, `reader`,
                `hypothetical`, `common`, or the id of an opponent or a source) and `ctx`
                (`root`, or the id of the open supposition). A unit with the force `report`
                also has `endorse`. A unit can list the map propositions it expresses in
                `props`.
            answers: Answers keyed by obligation id: an answer in the form for the
                obligation's kind, or `{"na": "<reason>"}`. For example
                `{"O:p01:REF:21": {"type": "bound", "ante": {"para": "p01", "span": [16, 17]}}}`.
            map: The argument map: `props` (for each proposition id, its `gloss` and its
                `kind`), `steps` (each with `id`, `prems`, `concl`, `mode`, `marker` and
                `ctx`, and optionally the step's `scheme`, the `slots` of its premises, and
                in `raised` the critical questions of the scheme that the reader raises),
                `attacks` (each with `id`, `src`, `tgt`, `how` and, for an undermining
                attack, `on`) and `thesis` (a proposition id). A step's marker is the id of
                the obligation that the reading answers with an inference, or `null` for a
                step that the text does not signal. For example
                `{"props": {"P1": {"gloss": "Each event has some cause."}}, "thesis": "P1"}`.
            forms: The forms of the propositions: `sig`, the signature (in `preds`, for
                each predicate symbol its `arity` and template `say`; in `consts`, for each
                constant symbol its words `say`; in `modals`, for each modality name its
                frame condition `frame` (`K`, `T`, `S4`, `S5` or `KD45`) and templates `box`
                and `dia`); `props` (for each proposition id, its `form` as text, and
                optionally its `alts`, its `liberties` and its lexical map `lex`; or
                `"form": null` with a `reason`); and `bridges` (for each step id, the forms
                of the premises that the step needs and the text does not state). For
                example `{"sig": {"preds": {"Rain": {"arity": 0, "say": "it rains"}}},
                "props": {"P1": {"form": "Rain", "lex": [{"sym": "Rain", "para": "p01",
                "span": [1, 2]}]}}}`. The section "Readings" of the usage text describes
                the language of forms.
            gist: The gist: `thesis` (a unit id, or `null`), and `supports` and `unargued`
                (lists of unit ids).
            reviews: Answers of the round-trip review of another reader's forms, keyed by
                that reader's name and then by proposition id: `say` (the form in words, as
                `check` with tier T4 rendered it), `answer` (`same`, `more`, `less` or
                `different`: what the form says compared with the words of the text) and
                `note` (optional). For example
                `{"b1": {"P1": {"say": "for each thing x: x works", "answer": "more"}}}`.
            remove: Ids of stored chains, units and map items to remove, and ids of
                obligations whose stored answers to remove. Removing a proposition also
                removes its stored form, and removing a step also removes its stored bridge
                premises.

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
        """Submit the author's intent sheet and return the result of its validation.

        The sheet states what the text is meant to say: the thesis, the claims and what
        supports each of them, what some words refer to, the opponents whose views the text
        presents, and the senses of terms. Every part is optional. Each call sends the whole
        sheet, which replaces the stored one. A sheet with an error is not stored: correct
        what the findings name, and send the sheet again. Only the author's side calls this
        tool; a blind reader never sees the sheet.

        Args:
            doc: Handle of the latest version of the document, for example `essay-3f9a@v001`.
            thesis: The thesis: `gloss` (the thesis in the author's words) and `at` (the
                words of the text that state it, for example
                `{"para": "p07", "span": [0, 14]}`, or `null`).
            claims: The claims: `gloss`, and optionally `id`, `at` and `supported_by` (the
                ids of the sheet's claims that support this claim).
            referents: What some words refer to: for the id of a `REF` obligation, the words
                of the antecedent. For example
                `{"O:p03:REF:21": {"para": "p03", "span": [4, 6]}}`.
            opponents: The opponents whose views the text presents: `id` (for example
                `humean`) and `paras` (the paragraphs that present the view).
            terms: The senses of terms: for each term in lower case, a note. For example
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
    """Return the `certify` request for a reader's reading of a version.

    The request holds the version's files, the lexicon documents, the stored runs of the
    document's proof files, and the documents of every profile in the profiles directory.

    Raises:
        store.StoreError: The workspace has no such version, or a file is faulty.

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
    """Write the certificate file from a `certify` response and return its path.

    The certificate directory receives the file, the record of its job, and the lexicon and
    profile documents of the request.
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
    """Return the certificate tools."""
    chosen, writing, jobs = context.settings, context.writing, context.jobs
    binary, workspace = chosen.binary, chosen.workspace

    async def state_of(job: str) -> dict[str, JSON]:
        """Ask the executable for a job's state, and store the certificate if there is one."""
        doc, record, run = store.load_job(workspace, job)
        request = {"job": job, "record": record, "run": run, "running": jobs.is_running(job)}
        response = await ask(binary, "job", request)
        certificate = response.get("certificate")
        if doc is not None and certificate is not None:
            store.save_certificate_record(workspace, doc, certificate)
        return response

    async def run_job(doc: str, job: str, path: Path, scope: anyio.CancelScope) -> None:
        """Run Lean on a certificate file, then store the outcome of the run and the certificate.

        A later `certify` call for the same version stops the job: its scope is cancelled
        and nothing from the job is stored.
        """
        with scope:
            async with context.lean:
                run = await prover.check_certificate(
                    chosen.project, path, command=chosen.lean, checker=chosen.checker
                )
            async with writing:
                del jobs.scopes[doc]
                store.save_run(workspace, doc, run.record())
                # A fault of the executable here recurs on the next `job` call, which reports
                # it to the client.
                with contextlib.suppress(procs.Failed, procs.Rejected, store.StoreError):
                    await state_of(job)

    @tool
    async def certify(doc: str, reader: str) -> CallToolResult:
        """Write a version's certificate file for a reading, and start Lean on it.

        A certificate is a Lean file that states the result of every check as a theorem:
        that the blocks fit the source; the obligations and what the reading does with them;
        the style rules of each pack that fail; the verdict of every step that the text
        presents as necessary; the labels of the steps; and the coherence findings for each
        profile. A theorem states the result as it is, so a certificate does not mean the
        text is free of faults. Lean checks the file with its kernel, which can take
        minutes, so this tool returns at once with a job handle: call `job` with it for the
        result.

        Call `check` with tier `T4` before this tool: a step that needs a proof gets its
        verdict from that check, and a step with no verdict gets no theorem. The result
        names every theorem with what it states, and every step without a theorem. A second
        call for the same version replaces its certificate and stops any job of that version
        that is still running.

        Args:
            doc: Handle of a document version, for example `essay-3f9a@v001`.
            reader: Name of the reader whose reading the certificate covers, for example
                `b1`. The reading must be well-formed.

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
        """Return the state of a job: Lean's run on a version's certificate file.

        The state is `running` while Lean checks the file: call this tool again later. It is
        `certified` if Lean accepted the file and every theorem is proved with only the
        three permitted axioms. It is `failed` if Lean rejected the file or a theorem is not
        proved: the text gives the state of each theorem and the start of Lean's output. It
        is `stopped` if the run hit its time limit, and `lost` if the server stopped before
        the run finished: call `certify` again.

        Once the run has finished, the result contains the document's certificate: the
        versions of the executable and of Lean, the hashes of the source, the reading and
        the lexicon, every theorem with its state and axioms, and the duration of the run.
        The server stores it in the version's file `cert/certificate.json`, next to
        `cert/Cert.lean`.

        Args:
            job: A job handle as returned by `certify`, for example
                `essay-3f9a@v001#1a2b3c4d`.

        """
        async with writing:
            return result(await state_of(job))

    return [certify, job]


def build_server(chosen: Settings) -> MCPServer:
    """Return the server for the given settings."""
    context = Context(settings=chosen, writing=anyio.Lock(), lean=anyio.Lock(), jobs=Jobs())

    @contextlib.asynccontextmanager
    async def running(_server: MCPServer) -> AsyncGenerator[None]:
        """Hold the jobs' task group while the server runs, and stop every job afterwards."""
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
    """Run the server over standard input and standard output."""
    build_server(settings(os.environ, Path.cwd())).run("stdio")
