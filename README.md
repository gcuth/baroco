# baroco

A checker for argumentative prose: academic philosophy first, humanities scholarship in general second. It tells a writer where a given text breaks a formally-specified house style, and also identifies precise passages in the text where a reader may interpret it differently from its (most likely) intended meaning, where it is incoherent, and where a conclusion does not follow from premises articulated elsewhere in the document. Every finding points at exact words.

The general concept here is substantially inspired by (and partially builds on) [kiranandcode's StoryLangLib](https://github.com/kiranandcode/StoryLangLib).

Fundamentally, `baroco` is a Lean 4 library and executable, with a thin MCP server so that a language model such as Claude can use it programmatically. The model reads and annotates the text. `baroco` fixes the words, decides which questions the model must answer, validates every answer, runs the checks and writes the report. It is deterministic, calls no model itself, and makes no network connection.

Note: in its current form, `baroco` is extremely experimental and speculative. (Anticipate strangeness, YMMV, etc.)

## An example

Take this paragraph:

> Every event has a cause. So there is something that caused every event. If something caused every event, it existed before anything else. Therefore something existed before anything else.

A reader (a fresh model session that sees only the text) makes a claim about what each sentence asserts, which sentences are offered as reasons for which, and what each says in first-order logic. baroco then reports, among other things:

```
F-0002 LOG-GAP error p01 [6, 7) "So": The conclusion C1 "One thing caused each event." of the
step s1 does not follow from its premise P1 "Each event has some cause.": in one situation, the
premise is true and the conclusion is false. The situation has 2 things: a and b. a caused a.
b caused b. a is an event. b is an event. Each other atomic statement is false. Readers: b1.
```

It also notes that the first sentence has a second reading on which the step *is* valid but circular (`LOG-ALT`, `LOG-CIRCULAR`), that the second step is valid (Lean checked the proof), and that the thesis is not established because it rests on the broken step (`ARG-THESIS-OUT`).

The countermodel was found by search and confirmed by evaluation. The valid step was proved by Lean. If you ask for a certificate, both results are restated as theorems and checked by Lean's kernel.

## What it checks

| Tier | Question | Needs from a model |
|---|---|---|
| T0 | Which lexical style rules does the text break? | nothing |
| T1 | Which structural style rules? | a syntax annotation (Universal Dependencies) |
| T2 | What does the text say to a reader who does not know what the author meant? Where do readers disagree with each other, or with the author's stated intent? | a *reading*: answers to the questions baroco derives from the text |
| T3 | Is the text coherent for a given kind of reader: terms defined before use, promises kept, questions answered, claims supported, objections answered, thesis established? | a reading with an argument map |
| T4 | Does each step that the text presents as necessary actually follow? | logical forms for the propositions |
| T5 | Can all of the above be certified? | nothing more: baroco writes a Lean file and Lean checks it |

Cheap tiers run first, and each is useful alone. T0 needs only the draft.

baroco does not claim that a reading is the right reading of the text, or that a premise is true. A reading is a model's judgement. The design makes a bad reading visible: baroco asks the questions, readers work blind and independently, ambiguity is recorded and not resolved, and forms are reviewed against the words. What it proves, though, is about the reading it was given. [docs/design.md](docs/design.md) sets out exactly what is proved and what is taken on trust.

## Getting started

You need [elan](https://github.com/leanprover/elan) (for Lean; the version is pinned in `lean-toolchain`), [uv](https://docs.astral.sh/uv/) and Python 3.11 or later.

### 1. Build

```sh
lake build                 # the library and .lake/build/bin/baroco
cd mcp && uv sync          # the MCP server's environment
```

### 2. Register the MCP server

For Claude Code, put this in `.mcp.json` at the root of the project you write in:

```json
{
  "mcpServers": {
    "baroco": {
      "command": "uv",
      "args": ["run", "--project", "/path/to/baroco/mcp", "baroco-mcp"],
      "env": {"BAROCO_HOME": "/path/to/workspace"}
    }
  }
}
```

The server stores its files in `BAROCO_HOME`, or in `.baroco/` under the directory where it starts. It runs the executable from this checkout, so the checkout must stay where it is. Name the server `baroco`: the agent kit refers to its tools as `mcp__baroco__…`.

### 3. Install the agent kit

For Claude Code, copy the kit into the same project, or into `~/.claude/` to have it everywhere:

```sh
mkdir -p .claude/agents .claude/skills/baroco
cp /path/to/baroco/kit/agents/*.md .claude/agents/
cp /path/to/baroco/kit/skill/SKILL.md .claude/skills/baroco/SKILL.md
```

| File | What it is |
|---|---|
| `kit/skill/SKILL.md` | the `baroco` skill: which tier to use when, the order of calls, and the rules that keep readers independent |
| `kit/agents/blind-reader.md` | the subagent `baroco-blind-reader`: reads a document given only its handle. It has five baroco tools and nothing else, and it starts without your project instructions |
| `kit/agents/syntax-reader.md` | the subagent `baroco-syntax-reader`: annotates the syntax of each paragraph |

### 4. Use it

Ask Claude to check a draft with baroco. A typical session:

1. `doc_open` with the draft returns a handle (`essay-3f9a@v001`) and the T0 style findings.
2. You decide about each finding: fix the text, or record why not (`finding_set`). After edits, `doc_revise` makes the next version; unchanged paragraphs keep everything already known about them.
3. For an uptake check, the drafting session records what you mean (`intent_put`), then starts a blind reader with the handle and nothing else. `diff` and `report` show where the reader's understanding departs from your intent.
4. `check` runs the coherence (T3) and validity (T4) checks on that reading.
5. `certify` and `job`, if you want a certificate.

Every tool result is text for a reader plus the same data in structured form. The tool `guide` serves the manual and a protocol for each role, so a model can find its own way.

Without Claude Code, any MCP client works: start a fresh agent for each blind reading and give it only the document handle and the name of its protocol (`read-blind`).

## Documentation

| To | Read |
|---|---|
| use the tools | [kit/usage.md](kit/usage.md), the manual. `guide` serves the same text, section by section |
| understand the design, the trust model and the limits | [docs/design.md](docs/design.md) |
| see or change the style rules | [docs/style.md](docs/style.md) |
| edit word classes, registers and triggers | [docs/lexicon.md](docs/lexicon.md) |
| read a certificate | [docs/certificate.md](docs/certificate.md) |
| work on the code | [docs/development.md](docs/development.md) |
| measure how well it works | [eval/README.md](eval/README.md) |
| see what is left to do | [TODO.md](TODO.md) |

## Repository

| Path | Content |
|---|---|
| `Baroco/`, `Main.lean` | the Lean library (every check) and the executable |
| `BarocoTest/` | the Lean tests |
| `mcp/` | the Python MCP server and its tests |
| `kit/` | the manual, the protocol texts, the subagent files and the skill |
| `lexicon/`, `profiles/` | data: word classes and triggers; the three assumed readers |
| `schema/`, `fixtures/` | a JSON Schema for each wire format; test data |
| `eval/` | evaluation sets and scripts |
| `docs/` | design and reference |

The executable also works alone. Each subcommand is a pure function from one JSON request on standard input to one JSON response on standard output:

```sh
baroco --help
echo '{"schema": "baroco/0.1"}' | baroco guide
jq -n --rawfile text draft.md --slurpfile base lexicon/base.json \
  '{schema: "baroco/0.1", text: $text, lexicon: {base: $base[0]}}' | baroco doc_open
```

## Development

```sh
scripts/ci.sh    # every check: build, Lean tests and linters, ruff, mypy, pyright, pytest
```

The build fails on any compiler or linter warning, and the Python tests require full branch coverage. [docs/development.md](docs/development.md) explains the layout, the rules for code and the test fixtures.

## Status

All six tiers are implemented and tested. On the evaluation set of 62 short arguments, baroco gives a verdict for 61 and no verdict is wrong. How well model readers find planted defects in prose, and how far two readers of the same model agree with a person, has not been measured yet; [eval/README.md](eval/README.md) describes those sets, and [TODO.md](TODO.md) lists what remains before 1.0.

The known limits, in brief: English only, a subset of Markdown, countermodels of up to four elements, modal logic over propositional letters only, and certificates for texts of up to about 3,000 words. Two readers that are the same model share habits, so their agreement is weaker evidence than it looks. [docs/design.md](docs/design.md#limits) has the full list.

## Licence

baroco is released under the MIT licence (see `LICENSE`). The approach comes from [StoryLangLib](https://github.com/kiranandcode/StoryLangLib) (MIT). Material ported from it retains its notice in `LICENSES/StoryLangLib.txt`, and each ported file names its source. `LICENSES/` also holds the notices for SCOWL (the list of common words) and the Unicode Character Database (the tables for the NFC check).
