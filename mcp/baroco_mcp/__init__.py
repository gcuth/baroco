"""MCP server for baroco.

The server exposes each subcommand of the `baroco` executable as an MCP tool.
It keeps the workspace on disk and controls the child processes. It contains
no checking logic.
"""

from typing import TYPE_CHECKING, TypeAlias

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence

JSON: TypeAlias = "str | int | float | bool | Mapping[str, JSON] | Sequence[JSON] | None"
"""A JSON value."""

SCHEMA = "baroco/0.1"
"""The id of the wire schema. The executable rejects each other id."""
