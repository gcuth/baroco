"""The version is the same in each file that holds it."""

import re
import tomllib
from importlib.metadata import version
from pathlib import Path

import pytest


@pytest.fixture(scope="module")
def lakefile_version(repo_root: Path) -> str:
    """Return the version in `lakefile.toml`, the source of the version."""
    lakefile = tomllib.loads((repo_root / "lakefile.toml").read_text(encoding="utf-8"))
    found: str = lakefile["version"]
    return found


def test_lakefile_version_is_three_numbers(lakefile_version: str) -> None:
    """The version has the form that `scripts/bump.sh` writes."""
    assert re.fullmatch(r"(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)", lakefile_version)


def test_pyproject_version_matches_lakefile(repo_root: Path, lakefile_version: str) -> None:
    """`mcp/pyproject.toml` has the version of `lakefile.toml`."""
    pyproject = tomllib.loads((repo_root / "mcp" / "pyproject.toml").read_text(encoding="utf-8"))
    assert pyproject["project"]["version"] == lakefile_version


def test_installed_version_matches_lakefile(lakefile_version: str) -> None:
    """The installed package has the version of `lakefile.toml`."""
    assert version("baroco-mcp") == lakefile_version
