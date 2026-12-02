"""Fixtures for every test module."""

from pathlib import Path

import pytest


@pytest.fixture(scope="session")
def repo_root() -> Path:
    """Return the root directory of the repository."""
    return Path(__file__).resolve().parents[2]
