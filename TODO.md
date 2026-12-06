# TODO

The implementation is complete: all six tiers are built and tested. What remains cannot be done by a builder. It needs the owner's decisions, data that only the owner can write, and measurements that need model readers and a person.

Setup for every task below: `lake build`, `cd mcp && uv sync`, the MCP server registered as `baroco`, and the agent kit installed (see the [README](README.md#getting-started)).

## Decisions

- [ ] Confirm the evaluation thresholds. [eval/README.md](eval/README.md#thresholds) lists them. They were proposed before anything was measured and are in force until changed.
    1. Decide whether each number stands.
    2. To change one, edit the constant (`THRESHOLD` in `eval/e2.py`; `GROUPS` and `CLEAN_THRESHOLD` in `eval/e3.py`), the expected strings in `mcp/tests/test_eval_e2.py` and `test_eval_e3.py`, and the table in `eval/README.md`. Run `scripts/ci.sh`.
    3. Once decided, delete the sentence in `eval/README.md` that says the owner has yet to confirm them.

- [ ] Check the names before publishing. Search for `baroco` on [Reservoir](https://reservoir.lean-lang.org), and open `https://pypi.org/project/baroco-mcp/` and `https://pypi.org/project/baroco/` (a 404 means the name is free). The PyPI names matter only if the server is ever published there: today it runs from a checkout, because it finds the executable, the lexicon and the profiles relative to the repository.

## House data

- [ ] Write the background lists of the three profiles. `profiles/specialist.json`, `layperson.json` and `sceptic.json` each have an empty `background`: the technical terms that this kind of reader already knows, so that a text may use them without defining them.
    1. Run two or three of your own drafts through tier T3: `doc_open`, then `lexicon` with `op: "audit"` and `op: "put"` to register the technical terms, then a blind reading, then `check` with `["T3"]`.
    2. Look at the `READ-TERM-UNDEF` and `READ-TERM-LATE` findings. For each term, ask whether a specialist in your field knows it. If so, add it to `background` in `profiles/specialist.json`, as a lower-case key (`"supervenience"`).
    3. Give `layperson.json` the much shorter list that an educated general reader knows. Give `sceptic.json` whatever your sceptical reader knows; the specialist's list is a reasonable start.
    4. Run `check` again: the findings for known terms are gone, and `READ-BACKGROUND` now lists the background terms each text relies on.
    5. Run `cd mcp && uv run pytest tests/test_profile_files.py --no-cov` to validate the files. The server reads them on every call, so nothing needs rebuilding, and the rest of the test suite does not depend on them.

- [ ] Set the house style in `lexicon/house.json`. It starts empty. [docs/style.md](docs/style.md) and [docs/lexicon.md](docs/lexicon.md) describe everything it can hold.
    1. Go through the catalogue in `docs/style.md`. For each rule you want to soften, tighten or switch off, add an entry under `rules`.
    2. Add your own banned words and phrases to the classes under `cls`, and remove base members you disagree with under `drop`.
    3. Add the attitude verbs your texts use to the `SCOPE` triggers, one entry per inflected form: `{"trigger": {"SCOPE": {"believes": {}, "believe": {}, "knows": {}, "know": {}}}}`.
    4. Run `cd mcp && uv run pytest tests/test_lexicon_files.py --no-cov` to validate the file. The server reads it on every call, and the rest of the test suite does not depend on it. Settings for one workspace only go in that workspace's `.baroco/lexicon/local.json`, which takes the same fields.

## Measurements

- [ ] Measure the precision of the style rules on your own documents. The threshold: of the style hits on ten real documents, at most one in ten is marked wrong.
    1. Start with three drafts and the lexical rules only: `doc_open`, then `report`.
    2. For every `STY-…` finding, read the quoted words and decide whether the hit is right. Record it with `finding_set`: a right hit as `fixed` or `waived`; a wrong one as `waived` with `blame: "lexicon"` (the word does not belong in the class here) or `blame: "tool"` (the rule itself misfires), and a reason.
    3. Extend to ten documents with tier T1: have a syntax reader annotate every paragraph, settle the words that `lexicon` `audit` lists, and run `style_check`. A hit caused by a wrong annotation is `reading-error`.
    4. Count, over all ten reports (`report` with `format: "json"`): the `STY-…` findings, and those whose `blame` is `lexicon`, `tool` or `reading`. The second number divided by the first must be at most 0.1.
    5. Separately, over *all* findings on those documents: if more than half are `reading-error`, stop and repair the reader protocols in `kit/protocols/` before going further.

- [ ] Run evaluation set E3 with model readers. [eval/README.md](eval/README.md#e3-seeded-defects) has the rules. This settles the uptake and coherence thresholds and forecast F2.
    1. `uv run --project mcp python eval/e3.py prepare WORKSPACE` (a new directory). It opens 300 documents and writes their handles to `WORKSPACE/e3.json`.
    2. Point the MCP server at it (`BAROCO_HOME=WORKSPACE`).
    3. For each handle, run two fresh blind readers, each given the handle and nothing else. The thresholds need the 30 clean passages and the six uptake and coherence defect types: 210 documents, 420 readings. In `e3.json` those are the entries whose `defect` is `null`, `ambiguous-pronoun`, `unclear-attribution`, `deleted-definition`, `late-definition`, `open-supposition` or `unkept-promise`; the handle is in `doc`. The three validity types (90 documents) have no threshold and also need forms. Leave them out, or do them last.
    4. This is too many to do by hand. A fresh headless session per reading should do it: `claude -p --agent baroco-blind-reader --allowedTools "mcp__baroco__*" "<handle>"`, run from a directory whose `.mcp.json` registers the server. The command has not been tried on this set. Run it on one document first, and confirm with `doc_status` that the reading is complete.
    5. `uv run --project mcp python eval/e3.py measure WORKSPACE`. Record the rates in `eval/README.md`, replacing the invented sample, and mark F2.

- [ ] Run evaluation set E4, with a parser and a person. [eval/README.md](eval/README.md#e4-agreement-between-readers) has the commands. This settles forecast F5.
    1. Install a Universal Dependencies parser. UDPipe 1 with an English model works: `BAROCO_PARSER="udpipe --tag --parse /path/to/english.udpipe"`.
    2. `prepare`, then `parse`.
    3. For each of the 40 handles in `WORKSPACE/e4.json`: two fresh blind readers, as for E3, and one syntax reader (`baroco-syntax-reader`, as `s1`).
    4. `sample` lists 100 obligations with their documents and questions.
    5. Answer them yourself, without looking at the readers' answers. For each document, have a session submit exactly your answers with `reading_put`, as the reader `{"id": "h1", "role": "human", "independence": "fresh", "saw": ["text", "words"]}`.
    6. `measure`. Record the result in `eval/README.md` and mark F5.

- [ ] Resolve the dated forecasts. F1 on 2 January 2027 (`style_check` used on ten distinct documents: the call log records calls but not their documents, so also count the documents in the workspaces you used); F4 on 5 March 2027 (the share of T4 findings on your own drafts decided `fixed`). Record both in the table in `eval/README.md`.

## Release 1.0.0

- [ ] When the tasks above that you consider blocking are done:
    1. `scripts/bump.sh 1.0.0`, then `scripts/ci.sh`.
    2. `git commit -am "Release 1.0.0"` and `git tag v1.0.0`.
    3. `git checkout main && git merge --ff-only develop`.
    4. `git push origin main develop --tags`.
