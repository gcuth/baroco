# Usage of baroco

baroco checks a draft of argumentative prose. A language model annotates the text. The server derives the questions, validates each submission, and reports findings that point at exact words. The server calls no model and makes no network connection.

## State of this build

This build has the checks that need no annotation: it cuts a draft into paragraphs and words, and it runs the style rules that read the words and the Markdown structure. Each result of `style_check` lists the rules. The checks that need a syntax annotation or a reading are not available yet.

## Order of calls

1. `doc_open` with the text of the draft, or with the path of its file. The result has the handle of the document, for example `essay-3f9a@v001`.
2. Give the handle to each later call.
3. `words` with the handle and some paragraph ids, to see the numbers of the words. An annotation refers to a word by its number.
4. `style_check` with the handle, to run the style rules again.
5. `finding_set` for each finding, to record what was decided.
6. `report` with the handle, for every finding with its decision.
7. After a change of the draft, `doc_revise` with the handle and the whole revised text. The result has the handle of the next version, for example `essay-3f9a@v002`. Give this handle to each later call.
8. `doc_status` with the handle, at any time, to see what is done and which call is next.

## Tools

| Tool | Input | Output |
|---|---|---|
| `guide` | `topic` (optional) | with no topic: the list of topics and the recommended first call; with a topic: the text of that topic |
| `doc_open` | `text` or `path`; `title` (optional); `packs` (optional) | the handle of the first version of the document; the paragraphs with their ids and word counts; the findings of the style rules that need only the words and the Markdown structure |
| `doc_revise` | `doc` (the last version); `text` or `path`; `packs` (optional) | the handle of the next version; for each paragraph its id, its word count and its status (`unchanged`, `changed`, `new`); the removed paragraphs; the findings |
| `doc_status` | `doc` | the state of the layers of each paragraph; the number of findings and of open findings; the tool to call next |
| `words` | `doc` (a handle); `paras` (paragraph ids) | the word tables of those paragraphs: for each word, a line with its number, a tab and the word |
| `style_check` | `doc` (a handle); `packs` (optional); `paras` (optional) | the findings of the style rules; the rules, each with the fact that it ran, with the layer that it needs, or with the layers that it ran without |
| `lexicon` | `op`: `get`, `audit` or `put`; `cls` (optional, with `get`); `doc` (with `audit`); `entries` and `reader` (with `put`) | `get`: the word classes of the lexicon with their members, or the members of one class. `audit`: the words of a document that are not common and have no register. `put`: the record of the decisions |
| `finding_set` | `doc`; `finding` (an id); `status`; `reason` (necessary for a waiver); `blame` (optional) | the record of the decision |
| `report` | `doc`; `format` (`markdown` or `json`); `min_severity` (optional) | the report: every current finding in text order, the checks that ran and that did not run, the waivers, the lexicon overrides, and the words with a register and who decided each one |

## Findings

A finding names its check, for example `STY-W02`, and has a severity: `error`, `warn` or `note`. It points at a span of words in one paragraph: `p01 [3, 4)` is word 3 of paragraph `p01`, and `[3, 6)` is the words 3, 4 and 5. The server cuts the quoted words of a finding from the source.

A line of a result is one finding: its id, its check, its severity, its place, the quoted words, and the message. For example:

```
F-0001 STY-W02 error p01 [1, 2) "delve": Stock vocabulary (class stock).
```

A quote of more than 12 words shows its first 6 words and its last 3 words, with `...` between them. The structured content and the report have every word.

A finding can be about the document as a whole, for example `STY-C07` (sentences of nearly one length). Such a finding has no place and no quoted words.

The style rules are in five packs: `tropes`, `clarity`, `format`, `estimative` and `scholarly`. With no argument `packs`, each pack runs. The pack `estimative` is for texts that give estimates of likelihood: in other texts, name the other packs. The report always runs each pack.

With the argument `paras`, `style_check` lists the findings in these paragraphs only. Use it after a change to one paragraph.

A finding has an id, for example `F-0012`. The finding keeps its id when a later call gives the same finding again.

A result lists 30 findings at most and gives the number of all findings. The tool `report` lists all of them.

The rules `STY-W03` (grand nouns) and `STY-W05` (force words) do not apply to a word that the local lexicon registers as `technical`.

A finding of a rule that reads a word class names the class, for example `class stock`. `lexicon` with the operation `get` and the name of the class gives the members of the class.

A rule cannot flag a word that nobody classified. `lexicon` with the operation `audit` lists the words of a document that are not in the list of common words and have no register. Each of them needs a register in the local lexicon: `technical` for a term of a field, `proper` for a proper name, `rare` for an uncommon word that is no term, or `plain`. Do not guess a register: the owner or a reader decides it.

`lexicon` with the operation `put` records such decisions: `entries` is `{"register": {"supervenience": "technical"}}`, with each word in lower case, and `reader` is the name of the reader who decided, for example `b1` or `owner`. The decisions are in the local lexicon of the workspace, with the name of the reader, and they hold for each document of the workspace. A later decision about a word replaces the earlier one.

Some rules run on the words, and a syntax annotation or a reading refines them. Without that layer, the text of a result has a line such as `Run without the layer syntax: STY-W04, STY-W06, STY-T06.` A finding of such a rule is an approximation. For example, `STY-W04` finds a form of `do` before `work`, and it cannot see that `work` is a verb in a question. Read the quoted words before you blame the text.

Some rules read sentences, for example `STY-S04` (three sentences in a row with the same first two words). With no syntax annotation, the server cuts a paragraph into sentences at the end marks. A sentence can start with a code span, with mathematics or with a citation key such as `@smith2020`: these have no words, so the first word of such a sentence is the word after them. This cut can be wrong, for example after an abbreviation that the lexicon does not have. The quoted words of a finding show the sentences as the server cut them.

The style rules do not read the words inside a quotation: the words between two double quotation marks, and the words of a block quotation. The rules of the pack `format` read them, because they are about the characters of the document.

Two rules read the markup at the start of a block. `STY-F02` finds a list item that starts with strong emphasis, such as `- **Speed:** the tool is fast.` `STY-F04` finds a paragraph that starts with emphasis or with strong emphasis, such as `**In short.** The tool is fast.` The finding quotes the words of the emphasis.

The rule `STY-Q03` finds a direct quotation whose citation has no page and no section: `Smith says "the result is robust" [@smith2020].` Give the place of the quoted words, as in `[@smith2020, p. 12]` or `@smith2020 [p. 12]`.

The rule `STY-F05` finds each heading. It is off by default, and a result names it in the line `Off: STY-F05.` The owner turns it on in the lexicon, for a text that must have no heading.

The author can waive a rule for one block of text in the source. The waiver is a comment on lines of its own before the block: `<!-- baroco: allow STY-F01 because the dashes are in a quoted title -->`. The rule then gives no finding in this block, and its hits there do not count for a budget. A result names these blocks in a line such as `Waived in the source: STY-F01 in p03.` The report lists each waiver with its reason and with the number of hits that it leaves out. A comment that starts with `baroco:` and waives nothing gives the finding `SRC-WAIVER`: correct the comment.

Some rules have a budget: for example, 2 em dashes for each document. Such a rule gives a finding only for each hit over the budget, and the message says which hit this is.

A rule can have two reactions. `STY-P01` gives a warning for a short sentence over its budget, and an error for a paragraph of one short sentence.

## Decisions about findings

For each finding, in this order:

1. Read the words that the finding quotes.
2. Decide whether the reading is wrong. If it is, call `finding_set` with the status `reading-error`, and correct the reading.
3. If the reading is not wrong, the text is at fault. Revise the text and call `doc_revise`: a finding that the new text does not have is no more. Or set `waived` and give the reason. The status `fixed` is a note for the time before the next version.

The status `open` removes an earlier decision. A decision is a new record of the findings log; no record changes. Only the owner or the drafting session sets a decision.

A waiver by `finding_set` is for one finding. A waiver in the source is for one rule in one block of text, and it stays with the text. Do not write a waiver in the source if the owner did not ask for it.

## Markdown

A draft is a Markdown text. A paragraph, a heading, a list item, a block quotation and a footnote definition are blocks of text: each has an id such as `p01` and a word table. `doc_open` gives the kind of each of them. The marker of a block, for example `#`, `>` or `-`, is no word.

Inside a block, the delimiters of emphasis and of a link are no words: `*not*` is the word `not`. A code span, a citation such as `[@key, p. 12]`, a footnote reference such as `[^1]`, mathematics between two `$`, and an HTML comment have no words.

The checks do not read a code block or an HTML comment. They also do not read a table, an HTML block, a thematic break, a setext heading, display mathematics, an indented block or a link reference definition: each of these gives the finding `SRC-UNSUPPORTED`. Write the content as text if the checks must read it.

A code block that no fence closes and a comment that no `-->` closes go on to the end of the draft, and text after the end of a comment on its line is in the block of the comment. The checks do not read these lines, and each of these blocks gives the finding `SRC-UNSUPPORTED` too. Close the block, or put the text on a line of its own.

The finding `SRC-NFC` is a note: the draft is not in Unicode NFC, or it is possibly not in it. For example, the letter `é` is the letter `e` and a combining accent. A word in such a form does not match its entry in the lexicon. Convert the draft to NFC.

The finding `SRC-COVER` means that the server cut the source wrongly. It is a fault of the tool and not of the text: set the blame `tool` and report it.

## Versions

A document has versions: `essay-3f9a@v001`, `essay-3f9a@v002`, and so on. `doc_revise` makes the next version from the whole revised text, and it takes the handle of the last version only.

A paragraph keeps its id in the next version. The result of `doc_revise` gives each paragraph a status. `unchanged`: the text of the paragraph is the same, also when the paragraph moved. `changed`: the paragraph has other words. `new`: the paragraph gets a new id, so the ids are not always in text order. The result also names the removed paragraphs. No later version uses their ids again.

A finding that is in the two versions keeps its id and its decision. A finding is in the two versions when its paragraph, its place in the paragraph and its quoted words are the same. A finding with the decision `fixed` that the text still has is open again: the result says so in a line that starts with `Open again`.

## Words

The server fixes the words of each paragraph. A paragraph has an id: `p01`, `p02`, and so on. A word has a number in its paragraph; the first word has the number 0. A punctuation mark is a word in this sense, but it does not count in a word count. A contraction such as `don't` is two words: `do` and `n't`. A hyphenated compound is one word.

## Rules for every tool

- A tool result has a text for the reader and structured content with the same data.
- When the input of a tool is not valid, the result is an error. The error text says how to correct the input.
- The server keeps its files in the workspace: the directory `.baroco/` where the server starts, or the directory in the environment variable `BAROCO_HOME`.
