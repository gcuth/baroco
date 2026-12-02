"""Helpers that more than one test module uses."""

from pathlib import Path

from baroco_mcp import server

REPO = Path(__file__).resolve().parents[2]
BINARY = REPO / ".lake" / "build" / "bin" / "baroco"
LEXICON = REPO / "lexicon"

PENDING_TOOLS: frozenset[str] = frozenset({"syntax_put"})
"""The subcommands of the executable that the server does not yet offer as tools."""


def settings(binary: Path, workspace: Path, lexicon: Path = LEXICON) -> server.Settings:
    """Return the settings of a server for a test."""
    return server.Settings(binary=binary, workspace=workspace, lexicon=lexicon)
