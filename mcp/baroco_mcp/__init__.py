"""MCP server for baroco.

The server exposes each subcommand of the `baroco` executable as an MCP tool.
It keeps the workspace on disk and controls the child processes. It contains
no checking logic.
"""
