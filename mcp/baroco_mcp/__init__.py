"""MCP server for baroco.

The server exposes every subcommand of the `baroco` executable as an MCP tool of the same
name, keeps the workspace on disk and runs the child processes. It contains no checking
logic: every decision about a check is made by the executable.
"""

from typing import TYPE_CHECKING, TypeAlias

if TYPE_CHECKING:
    from collections.abc import Mapping, Sequence

JSON: TypeAlias = "str | int | float | bool | Mapping[str, JSON] | Sequence[JSON] | None"
"""A JSON value."""

SCHEMA = "baroco/0.1"
"""Id of the wire schema, carried by every request and response. The executable rejects any
other id."""
