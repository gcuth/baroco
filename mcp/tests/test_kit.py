"""The agent kit: the subagent files and the skill of `kit/`.

The files are for Claude Code. A test cannot start a subagent, so these tests
make sure of what the files say: the fields of their frontmatter are fields
that the documents of Claude Code name, a role has the tools of its protocol
text and no other tool, and the skill names tools, topics and subagents that
exist.
"""

import re
from pathlib import Path
from typing import Any, cast

import pytest
import yaml

from baroco_mcp import server
from tests.helpers import PROTOCOL_TOOLS, REPO

AGENTS = REPO / "kit" / "agents"
SKILL = REPO / "kit" / "skill" / "SKILL.md"

AGENT_FIELDS = frozenset(
    {
        "name",
        "description",
        "tools",
        "disallowedTools",
        "model",
        "permissionMode",
        "maxTurns",
        "autoCompactWindow",
        "skills",
        "mcpServers",
        "hooks",
        "memory",
        "background",
        "omitClaudeMd",
        "effort",
        "isolation",
        "color",
        "initialPrompt",
        "experimental",
    }
)
"""The fields of the frontmatter of a subagent file (the documents of Claude Code, 2026-12-03).

Claude Code ignores a field that it does not know, and it reports no error: a
wrong spelling of `omitClaudeMd` would give the project instructions to a blind
reader. So a file of the kit has fields of this list only.
"""

SKILL_FIELDS = frozenset(
    {
        "name",
        "description",
        "when_to_use",
        "argument-hint",
        "arguments",
        "disable-model-invocation",
        "user-invocable",
        "allowed-tools",
        "disallowed-tools",
        "model",
        "effort",
        "context",
        "agent",
        "background",
        "hooks",
        "paths",
        "shell",
        "metadata",
        "license",
        "compatibility",
    }
)
"""The fields of the frontmatter of a skill file (the documents of Claude Code, 2026-12-03)."""

LISTING_LIMIT = 1536
"""The number of characters of the description of a skill that the list of skills shows."""

SKILL_LINES = 500
"""The documents of Claude Code ask for a skill file with fewer lines than this."""

ROLES = {"blind-reader": "read-blind", "syntax-reader": "annotate-syntax"}
"""The subagent files of the kit: for the name of a file, the topic of its protocol text."""

PREFIX = "mcp__baroco__"
"""The start of the name of a tool of the server `baroco` in Claude Code."""


def parts_of(path: Path) -> tuple[dict[str, Any], str]:
    """Return the frontmatter of a file of the kit as a mapping, and its body.

    The frontmatter is a YAML mapping between two lines `---` at the start of
    the file.
    """
    text = path.read_text(encoding="utf-8")
    assert text.startswith("---\n")
    front, body = text[4:].split("\n---\n", 1)
    loaded: object = yaml.safe_load(front)
    assert isinstance(loaded, dict)
    return cast("dict[str, Any]", loaded), body


def tools_of(front: dict[str, Any]) -> list[str]:
    """Return the tools of a subagent file: the items of the list in its field `tools`.

    Each item is the name of a tool of the server `baroco`, and it is in the
    list one time. The result has the names without the prefix of the server.
    """
    listed: object = front["tools"]
    assert isinstance(listed, list)
    names = [str(item) for item in cast("list[object]", listed)]
    assert names == listed
    assert len(set(names)) == len(names)
    assert all(name.startswith(PREFIX) for name in names)
    return [name.removeprefix(PREFIX) for name in names]


def code_names(text: str) -> set[str]:
    """Return each name in code marks of a text."""
    return set(re.findall(r"`([^`\n]+)`", text))


def test_the_kit_has_a_subagent_file_for_each_role_that_is_a_new_agent() -> None:
    """A blind reader and a syntax reader are agents of their own, each with a protocol text."""
    assert {path.stem for path in AGENTS.glob("*.md")} == set(ROLES)
    assert set(ROLES.values()) <= set(PROTOCOL_TOOLS)


@pytest.mark.parametrize("role", sorted(ROLES))
def test_a_subagent_file_has_known_fields_and_the_tools_of_its_protocol(role: str) -> None:
    """A subagent has a name, a description and the tools of its protocol text, and no other tool.

    A tool is named as Claude Code names a tool of the MCP server `baroco`. The
    list has no tool of Claude Code itself, so the subagent can open no file.
    """
    front, body = parts_of(AGENTS / f"{role}.md")
    assert set(front) <= AGENT_FIELDS
    assert front["name"] == f"baroco-{role}"
    assert re.fullmatch(r"[a-z][a-z0-9-]*", front["name"])
    description = front["description"]
    assert isinstance(description, str)
    assert description.strip() == description
    assert "\n" not in description
    assert set(tools_of(front)) == PROTOCOL_TOOLS[ROLES[role]]
    assert "disallowedTools" not in front
    # The project instructions of the author do not reach the subagent.
    assert front["omitClaudeMd"] is True
    # The body sends the subagent to its protocol text, and it names tools of the role only.
    assert f"`{ROLES[role]}`" in body
    assert code_names(body) & set(server.TOOLS) <= PROTOCOL_TOOLS[ROLES[role]]


def test_the_blind_reader_stops_if_its_caller_says_more_than_the_handle() -> None:
    """The body of the blind reader has the rule that keeps its reading independent."""
    front, body = parts_of(AGENTS / "blind-reader.md")
    assert set(tools_of(front)) == {
        "guide",
        "blind_packet",
        "words",
        "obligations",
        "reading_put",
    }
    assert "do not read" in body
    assert "`blind_packet`" in body
    # The description tells the caller what to give, and what not to give.
    assert "handle" in front["description"]
    assert "nothing else" in front["description"]


def test_the_skill_has_known_fields_and_names_what_exists() -> None:
    """The skill names tools of the server, topics of `guide` and subagents of the kit."""
    front, body = parts_of(SKILL)
    assert set(front) <= SKILL_FIELDS
    assert front["name"] == "baroco"
    listing = front["description"] + front.get("when_to_use", "")
    assert 0 < len(listing) <= LISTING_LIMIT
    assert len(SKILL.read_text(encoding="utf-8").splitlines()) < SKILL_LINES
    named = code_names(body)
    # Each tier of this build, the order of the calls, the independence rule and the order
    # of the decisions (the specification, section 15.3).
    assert {"T0", "T1", "T2"} <= set(re.findall(r"\bT\d\b", body))
    headings = re.findall(r"^## (.+)$", body, flags=re.MULTILINE)
    assert headings == [
        "When to use each tier",
        "The order of the calls",
        "The independence rule",
        "The order of the decisions",
        "Where the details are",
    ]
    # A name in code marks with the form of a tool name is a tool of the server.
    assert {name for name in named if re.fullmatch(r"[a-z]+_[a-z_]+", name)} <= set(server.TOOLS)
    tools = named & set(server.TOOLS)
    assert {"doc_open", "doc_revise", "intent_put", "diff", "report", "finding_set"} <= tools
    # Each protocol text is a topic that the skill names, and each subagent of the kit too.
    assert set(PROTOCOL_TOOLS) <= named
    agents = {parts_of(path)[0]["name"] for path in AGENTS.glob("*.md")}
    assert agents <= named
    assert {name for name in named if name.startswith("baroco-")} == agents


RESULT_LIMIT = 40_000
"""The number of characters that a text for a subagent stays below.

Claude Code saves a text result of more than 50,000 characters to a file (its
documents, 2026-12-03). A subagent of the kit has no tool that opens a file,
so it cannot read such a result. The packet of a blind reader has the same
limit (`test_blind_packet.py`).
"""


def test_a_text_that_a_subagent_reads_is_not_too_large_for_one_result() -> None:
    """Each protocol text and each section of the usage text is small enough for one result.

    The usage text as a whole is for the drafting session, which can open a
    file. A subagent asks `guide` for a section.
    """
    usage = (REPO / "kit" / "usage.md").read_text(encoding="utf-8")
    sections = re.split(r"^## ", usage, flags=re.MULTILINE)
    assert len(sections) > 1
    assert max(len(section) for section in sections) < RESULT_LIMIT
    for path in (REPO / "kit" / "protocols").glob("*.md"):
        assert len(path.read_text(encoding="utf-8")) < RESULT_LIMIT


def test_the_readme_says_how_to_install_the_kit() -> None:
    """The README names the directory of Claude Code for each part of the kit."""
    readme = (REPO / "README.md").read_text(encoding="utf-8")
    assert "kit/agents/" in readme
    assert ".claude/agents/" in readme
    assert "kit/skill/SKILL.md" in readme
    assert ".claude/skills/baroco/SKILL.md" in readme
