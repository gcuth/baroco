"""The root module of the library lists each module of the executable."""

from pathlib import Path

NOT_IN_THE_EXECUTABLE = {"Baroco.Logic.Tactic"}
"""The modules of the library that no module of the executable imports. The tactic set
imports the elaborator of Lean: Lean reads it when it checks a proof file."""


def test_root_module_lists_each_module_in_order(repo_root: Path) -> None:
    """`Baroco.lean` imports each module under `Baroco/`, in the order of the names."""
    lines = (repo_root / "Baroco.lean").read_text(encoding="utf-8").splitlines()
    listed = [line.removeprefix("import ") for line in lines if line.startswith("import ")]
    files = (repo_root / "Baroco").rglob("*.lean")
    modules = {".".join(path.relative_to(repo_root).with_suffix("").parts) for path in files}
    assert listed == sorted(modules - NOT_IN_THE_EXECUTABLE)
