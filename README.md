# baroco

A logical checker for argumentative, philosophical, and scholarly prose (with a Lean 4 core and an MCP surface).

`docs/SPEC.md` is the specification. `TODO.md` is the build plan and shows what is complete.

## Status

The project is at milestone M0 (skeleton). The executable prints its version. No check is available yet.

## Build

The build needs [elan](https://github.com/leanprover/elan). The file `lean-toolchain` pins the Lean version.

```sh
lake build    # build the library and the executable
lake test     # run the Lean tests
lake lint     # run the Lean linters
.lake/build/bin/baroco --version
```

A build fails on each compiler warning and each linter warning.

## Checks

```sh
scripts/ci.sh               # run every check; CI runs the same script
scripts/forbidden.sh        # search the sources for forbidden constructs
scripts/forbidden.test.sh   # test that search against fixtures/forbidden
```

The checking path is every Lean file under `Baroco/` outside `Baroco/Wire/`. It must not contain `partial` definitions, `unsafe`, `implemented_by` or `extern`. No file can contain `sorry`, `native_decide` or an `axiom` declaration. Do not write these words in comments: the search reads text, not syntax.

`BarocoTest/Audit.lean` checks the same rules in the compiled environment, as part of `lake test`. It also rejects each axiom outside `propext`, `Classical.choice` and `Quot.sound`, and each definition on the checking path that uses well-founded recursion, because the kernel cannot evaluate such a definition quickly.

## Versions

`lakefile.toml` holds the version. To change it, run `scripts/bump.sh <major.minor.patch>`. Each version has a Git tag `v<version>`.

## Licence

MIT. See `LICENSE`.
