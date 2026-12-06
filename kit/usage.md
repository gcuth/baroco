# Using baroco

baroco checks a draft of argumentative prose. A language model annotates the text. The server derives the questions, validates every submission, and reports findings that point at exact words. The server calls no model and makes no network connection.

This manual describes the tools, the formats and the checks. Each heading below is a section: `guide` with the topic `usage` and a `section` returns that section alone, for example `Readings`.

## Tiers

The checks come in six tiers. A later tier needs more from a reader, and each tier is useful without the ones after it.

| Tier | What it checks | What it needs | Tools |
|---|---|---|---|
| T0 | style rules that read the words and the Markdown structure | the text | `doc_open`, `style_check` |
| T1 | style rules that read sentences and syntax trees | a syntax annotation of each paragraph | `syntax_put`, then `style_check` |
| T2 | uptake: what the text says to a reader who does not know what the author means | a reading by a blind reader; an intent sheet from the author | `blind_packet`, `reading_put`, `intent_put`, `diff` |
| T3 | coherence for an assumed reader: terms, references, promises, questions, claims, inferences, suppositions, objections, the thesis | a reading with an argument map and no open obligation; a profile | `check` with `["T3"]` |
| T4 | validity of each step that the text presents as necessary | the forms of the map's propositions | `check` with `["T4"]` |
| T5 | a certificate: every result restated as a Lean theorem | a reading; tier T4 first, for the verdicts | `certify`, `job` |

T2 does not need T1. T3 and T4 need the reading of T2. `report` and `doc_status` cover every tier up to T4.

## Order of calls

1. `doc_open` with the text of the draft, or the path of its file. The result has the handle of the document, for example `essay-3f9a@v001`, and the T0 findings.
2. Give the handle to every later call.
3. `words` with some paragraph ids shows the word numbers. Annotations refer to words by number.
4. `finding_set` records what was decided about a finding. `report` lists every finding with its decision.
5. After the draft changes, `doc_revise` with the handle and the whole revised text. The result has the handle of the next version, for example `essay-3f9a@v002`. Use it from then on.
6. `style_check` runs the style rules again. `doc_status` says, at any time, what is done and which call comes next.

The other layers are the work of a reader, and each role has a protocol that `guide` serves by topic. A protocol says what the role does, with which tools, and by which rules.

| Topic | Role |
|---|---|
| `read-blind` | a blind reader: a new agent that has the text and nothing else |
| `annotate-syntax` | a syntax reader: annotates each paragraph |
| `formalise` | the reader of an argument map: gives the forms of its propositions |
| `review-forms` | a reviewer: a new agent that compares each form, in words, with the text |
| `triage` | the owner or the drafting session: decides what is at fault for each finding |
| `revise` | the drafting session: makes the next version and restores its layers |

- Syntax (T1): for each paragraph, `words` and then `syntax_put`. See "Syntax annotations".
- Uptake (T2): the drafting session first records what the author means with `intent_put`. It then starts a new agent and gives it only the handle and the task of reading blind. That agent calls `blind_packet` and `reading_put`. Afterwards `diff` compares intent with uptake. See "Intent sheet", "Blind reader" and "Comparison".
- Coherence (T3): `check` with the handle, the reader's name and `["T3"]`, once the reader has answered every obligation. See "Coherence checks".
- Validity (T4): the reader adds forms with `reading_put`, and then `check` runs with `["T4"]`. See "Forms" and "Validity checks".

## Tools

| Tool | Input | Output |
|---|---|---|
| `guide` | `topic` (optional); `section` (optional, with a topic) | with no topic: the topics, their sections and the recommended first call; with a topic: its text; with a section: that section only |
| `doc_open` | `text` or `path`; `title` (optional); `packs` (optional) | the handle of the first version; the paragraphs with ids and word counts; the T0 findings |
| `doc_revise` | `doc` (the latest version); `text` or `path`; `packs` (optional) | the handle of the next version; each paragraph's id, word count and status (`unchanged`, `changed`, `new`); removed paragraphs; stale annotations; stale paragraphs of each reading and of the intent sheet; the findings |
| `doc_status` | `doc`; `profile` (optional) | for each paragraph, the state of its words, of each reader's annotation and of each reader's reading; open obligations per reading; the state of the intent sheet; findings and open findings per tier; the tool to call next |
| `words` | `doc`; `paras` | the word table of each paragraph: one line per word, with its number, a tab and the word |
| `style_check` | `doc`; `packs` (optional); `paras` (optional) | the style findings; each rule with whether it ran, the layer it lacks, or the layers it ran without |
| `lexicon` | `op`: `get`, `audit` or `put`; `cls` (optional, with `get`); `doc` (with `audit`); `entries` and `reader` (with `put`) | `get`: the classes with their members, the registers and senses, or one class. `audit`: the words of a document that nobody has classified. `put`: the recorded decisions |
| `finding_set` | `doc`; `finding` (an id); `status`; `reason` (required for a waiver); `blame` (optional) | the recorded decision |
| `report` | `doc`; `format` (`markdown`, `json` or `argdown`); `min_severity` (optional); `profile` (optional) | every current finding of tiers T0 to T4 in text order, with: what tier T4 knows of each reading; which checks ran and which did not; the annotations and their states; obligation counts; each reader's record; the agreement of each comparison; the intent sheet's state; waivers; lexicon overrides; registers; the lexicon audit |
| `syntax_put` | `doc` (the latest version); `para`; `reader` (a name); `conllu` | accepted or rejected; the number of sentences and rows; the findings; the obligations that an accepted annotation adds |
| `syntax_parse` | `doc` (the latest version); `para`; `reader` (optional; `parser` by default) | the result of `syntax_put` for the rows that the server's parser gives the paragraph |
| `obligations` | `doc`; `paras` (optional); `kinds` (optional) | every question a reader must answer, with its id, its words and the form of its answer; the number of places where a narrow form raised nothing |
| `blind_packet` | `doc` (the latest version); `paras` (optional); `level` (`words` or `syntax`); `reader` (optional) | the packet of a blind reader, as text: the reader's record, the protocol, the text, and the word table and obligations of each paragraph to read; the later paragraphs and the call for the next packet |
| `reading_put` | `doc` (the latest version); `reader` (the reader's record); `chains`, `units`, `answers`, `map`, `forms`, `gist`, `reviews`, `remove` (each optional) | accepted or rejected; the findings; obligation counts; the first obligations still open |
| `intent_put` | `doc` (the latest version); `thesis`, `claims`, `referents`, `opponents`, `terms` (each optional) | accepted or rejected; the findings; the size of each part of the sheet |
| `source_put` | `key` (a citation key, such as `smith2020`); `text` or `path` | the number of words of the registered source text |
| `diff` | `doc`; `a` and `b` (a reader's name, or `intent`); `kinds` (optional) | the agreement for each kind of item, and a finding for each contested item |
| `check` | `doc`; `reader` (a reader with a reading); `tiers` (`["T3"]`, `["T4"]` or both); `profile` (optional); `steps` and `budget` (optional, for T4) | the findings of those tiers on the reading, for the profile; the paragraphs that an open obligation blocks; the labels of the steps; with T4, the verdict of each step that the text presents as necessary |
| `reader_state` | `doc`; `reader`; `profile`; `at` (a unit id) | the state of a reader after that unit, what the unit added to it, and what it removed |
| `certify` | `doc`; `reader` | the handle of a job, and each theorem of the certificate with what it states. The server writes the certificate and starts Lean on it |
| `job` | `job` (a job handle) | the state of the job: `running`, `certified`, `failed`, `stopped` or `lost`; when the run has ended, the certificate |

A `profile` is `specialist`, `layperson` or `sceptic`. Without one, the profile is `specialist`.

## Findings

A finding names its check, for example `STY-W02`, and has a severity: `error`, `warn` or `note`. It points at a span of words in one paragraph: `p01 [3, 4)` is word 3 of paragraph `p01`, and `[3, 6)` is words 3, 4 and 5. The server cuts the quoted words from the source itself.

One line of a result is one finding: its id, check, severity, place, quoted words and message, then the readers it rests on and its flags.

```
F-0001 STY-W02 error p01 [1, 2) "delve": Stock vocabulary (class stock).
F-0007 STY-S03 error p02 [21, 25) "Is that so?": Question answered at once (a rhetorical question). Readers: b1. Flags: corroborated.
```

- A quote of more than 12 words shows its first 6 and last 3 words with `...` between. The structured content and the report have every word.
- A finding can be about the whole document, for example `STY-C07`. It then has no place and no quote.
- A finding keeps its id (`F-0012`) whenever a later call produces the same finding again, and across versions while its paragraph, place and quoted words stay the same.
- A result lists at most 30 findings and gives the total. `report` lists all of them.
- The prefix of a check says where it comes from: `SRC` the source, `SYN` a syntax annotation, `OBL` the obligations, `DIFF` a comparison, `READ` and `ARG` a reading and its argument map, `LOG` the logic, `STY` a style rule.

A finding that rests on a reader's annotation or reading names that reader. Read what the reader said before you blame the text. Three flags qualify such a finding:

| Flag | Meaning |
|---|---|
| `corroborated` | two fresh readers, with no reader in common, produced the same check at the same words. This is the best sign that the text itself is at fault |
| `not-independent` | the finding rests only on readings by the drafting session, which was reading its own text. It says little about how the text reads to anyone else |
| `analysis-dependent` | the finding disappears under a live alternative analysis of a word, which the message names. The sentence can be read in a way that has no such fault |

## Decisions about findings

For each finding, in this order:

1. Read the words that the finding quotes.
2. Decide whether a reader's layer is wrong. If so, call `finding_set` with the status `reading-error`, and correct the layer.
3. Otherwise the text is at fault. Revise it and call `doc_revise`: a finding that the new text no longer produces is gone. Or set `waived`, with a reason.

The status `fixed` is a note for the time before the next version; if the next version still has the finding, it opens again. The status `open` withdraws an earlier decision. A decision is a new record in the findings log, and no record ever changes. Only the owner or the drafting session records decisions.

A waiver through `finding_set` covers one finding. A waiver in the source covers one rule in one block and stays with the text (see "Style rules"). Do not write a waiver into the source unless the owner asks.

## Style rules

The rules are in five packs: `tropes`, `clarity`, `format`, `estimative` and `scholarly`. Without `packs`, every pack runs. The `estimative` pack is for texts that give estimates of likelihood; for other texts, name the other packs. The report always runs every pack.

With `paras`, `style_check` lists only the findings in those paragraphs. Use it after changing one paragraph.

### Layers

Some rules need only the words. Others need a syntax annotation or a reading, and do not run without one: `Not run, because the layer syntax is absent: STY-W09.` Others run on the words and are refined by a later layer; until then the result is an approximation, and says so: `Run without the layer syntax: STY-W04, STY-W06, STY-T06.` When some paragraphs have the layer and some do not, the line names the ones that lack it: `Run without the layer syntax for p03: STY-S02, STY-S04.`

An approximate finding needs a second look. `STY-W04` finds a form of `do` before `work`, and from the words alone it cannot tell that `work` is a verb in a question. With an annotation it reports only when `work` depends on that `do` and the subject is not a person: `we do the hard work` is fine.

### Sentences

Without an annotation, the server cuts a paragraph into sentences at the end marks. The cut can be wrong, for example after an abbreviation that the lexicon does not know. A code span, mathematics or a bare citation key has no words, so a sentence that starts with one begins, for the rules, at the word after it. The quoted words of a finding show the sentences as the server cut them.

### Quotations

The rules skip words inside double quotation marks and inside a block quotation: they are not the author's words. The `format` pack reads them anyway, because it is about the characters of the document.

### Budgets

Some rules allow a number of hits: 2 em dashes per document, or 1 agentless passive per 10 clauses. Such a rule reports only the hits over its budget, and the message says which hit it is. A rule can also react more strongly to one kind of hit: `STY-P01` warns about a short sentence over its budget, and reports a paragraph that is one short sentence as an error.

### Declared terms

`STY-W03` (grand nouns), `STY-W05` (force words), `STY-S15` (noun stacks) and `STY-T08` (coined labels) leave alone a word that the lexicon registers as `technical`.

### Rules that read a reading

Each of these rules evaluates the document once per reader. A finding that appears only under one reader's reading names that reader, and each reader has a finding of their own. A finding from the words alone stays as long as at least one reader's view still produces it. So what a reader records decides what these rules can see:

| Rules | They read | They find |
|---|---|---|
| `STY-S01` | the answer to each `NEGC` | a denial followed by a correction (`It is not a bug, but a feature.`). An error if the answer is `{"claim": null}`: the text argues against nobody |
| `STY-S03` | the answer to each `QUEST` | a question that the reader takes as rhetorical |
| `STY-S08` | the answer to each `RANGE` | a range whose ends no scale joins (`from startups to banks`): the answer `{"scale": null}` |
| `STY-T05` | the answer to each `STANCE` | `clearly`, `of course` and the like. A warning from the words alone; an error for a reader whose answer names no supporting unit |
| `STY-Q01` | the answer to each `QUOTE` | a quotation with no source: the answer `{"source": null}` |
| `STY-E01`, `STY-E04` | the force and holder of each unit | a vague likelihood word (`might`) or a certainty word (`definitely`), but only in a unit that the author asserts. Give a reported view a unit of its own with the force `report`: the unit of a word is the shortest unit that contains it |
| `STY-P04`, `STY-P05`, `STY-P06` | chains, and answers that link sentences | a closing sentence that adds nothing; two adjacent sentences with no link; a contrast with nothing (`Kant liked walks. However, the weather was bad.`) |
| `STY-C03` to `STY-C06` | the force and propositions of each unit, and the steps of the map with their schemes | a point asserted more than three times; signposting; a concession that the text then ignores; three analogies in a row |
| `STY-S12`, `STY-P02` | the kind of each chain | a thing doing what only a person does (`The method assumes …`); a short sentence with an abstract subject (`Trust is fragile.`) |
| `STY-T08` | units with the force `define` | a coined label (`the complexity trap`). A warning; an error for a reader when the label recurs and no unit defines it |

Two sentences are linked if a chain has a mention in each, or if an answer of the reader has an end in each. The ends of an answer are the first word of its obligation, the words of each unit it names, and any words it names directly. So a connective links the sentences of its two sides, a pronoun links its sentence to those of its chain, and a question links its sentence to the one that answers it.

`STY-P04` to `STY-P06` report that a reading *lacks* something, so they read a sentence only if the reading answers every obligation at its words and the sentence has no place where a narrow form raised no question. To let these rules work, give each chain with all of its mentions and its kind, answer every obligation, give each unit its force and its propositions, and give the steps of the map with their schemes.

### Quotations and sources

`STY-Q02` finds a quotation whose words are not in its source: `Smith says "the result is not robust" [@smith2020, p. 4].` where the source says `the result is robust`. It needs the text of the source: register it with `source_put` under its citation key. All documents of the workspace share the registered texts. A citation belongs to a quotation when both are in one sentence, and the rule checks a quotation only if every source it cites is registered. It compares words; case and punctuation make no difference. Mark what you leave out with an ellipsis (`...` or `…`) and what you add with square brackets: `"the [first] result ... is new"`. `STY-Q03` finds a quotation whose citation has no page or section; write `[@smith2020, p. 12]` or `@smith2020 [p. 12]`.

### Markup

`STY-F02` finds a list item that opens with strong emphasis (`- **Speed:** the tool is fast.`), and `STY-F04` a paragraph that opens with emphasis. `STY-F05` finds every heading; it is off by default (`Off: STY-F05.`), and the owner turns it on for a text that must have none.

### Waivers in the source

An author can waive one rule for one block with a comment on its own lines before the block: `<!-- baroco: allow STY-F01 because the dashes are in a quoted title -->`. The rule then reports nothing in that block, and its hits there do not count against a budget. A result names the waived blocks (`Waived in the source: STY-F01 in p03.`), and the report lists each waiver with its reason and the number of hits it hides. A comment that starts with `baroco:` but waives nothing produces the finding `SRC-WAIVER`: correct the comment.

## Lexicon

A finding of a rule that reads a word class names the class, for example `class stock`. `lexicon` with `op: "get"` and `cls` returns the members of a class.

A rule cannot flag a word that nobody has classified. `lexicon` with `op: "audit"` lists the words of a document that are not in the list of common words and have no register. Each needs one in the workspace's local lexicon:

| Register | For |
|---|---|
| `technical` | a term of a field. Its first use raises a `TERM` obligation, and the coherence checks ask where it is defined |
| `proper` | a proper name |
| `rare` | an uncommon word that is not a term |
| `plain` | an ordinary word |

Do not guess a register: the owner or a reader of the text decides it.

With syntax annotations the audit reads lemmas, so a register for `supervene` covers `supervenes`. It then has two more lists: verbs with no decision on the class `animate` (what only a person does, such as `argue` and `believe`), and nouns that look like nominalisations (such as `payment`) with no decision on the class `nominal` (nouns that name an action). A word has a decision once it is in any class or has a register; `plain` says that it belongs in no class. The rules that ask who performs an action read these two classes.

The report repeats the two lists under "Lexicon audit" and says whether the `clarity` pack is certified for the document: every paragraph has an annotation in force and both lists are empty. Until then, a rule of that pack can miss a fault.

`lexicon` with `op: "put"` records decisions, with the name of the reader who made them (`b1`, `owner`):

```json
{"register": {"supervenience": "technical", "rise": "plain"},
 "cls": {"animate": ["argue"], "nominal": ["payment"]},
 "sense": {"cause": ["efficient", "final"]}}
```

- Words are in lower case. The decisions hold for every document of the workspace, and a later decision about a word replaces the earlier one.
- Add a word to a class only if a reader of the text decided it. A wrong member produces wrong findings in every later document.
- `sense` is for a technical term that the text uses in more than one sense: two or more ids of lower-case letters, digits and hyphens. Every use of the term then raises a question about its sense.

## Markdown

A draft is Markdown. A paragraph, a heading, a list item, a block quotation and a footnote definition are blocks of text: each has an id such as `p01` and a word table, and `doc_open` reports its kind. The marker of a block (`#`, `>`, `-`) is not a word.

Inside a block, the delimiters of emphasis and of a link are not words: `*not*` is the word `not`. A code span, a citation such as `[@key, p. 12]`, a footnote reference such as `[^1]`, mathematics between two `$`, and an HTML comment have no words.

The checks do not read code blocks or HTML comments. Nor do they read a table, an HTML block, a thematic break, a setext heading, display mathematics, an indented block or a link reference definition; each of these produces the finding `SRC-UNSUPPORTED`, so nothing is skipped silently. Write the content as text if the checks must read it. An unclosed code fence or comment runs to the end of the draft and is reported the same way: close it.

Two more findings concern the source:

- `SRC-NFC`, a note: the draft is not in Unicode NFC, or may not be (for example `é` written as `e` plus a combining accent). Such a word does not match its lexicon entry. Convert the draft to NFC.
- `SRC-COVER`: the server cut the source wrongly. This is a fault of the tool, not the text. Set the blame `tool` and report it.

## Versions

A document has versions: `essay-3f9a@v001`, `essay-3f9a@v002`, and so on. `doc_revise` makes the next one from the whole revised text, and accepts the handle of the latest version only.

A paragraph keeps its id across versions. `doc_revise` gives each paragraph a status: `unchanged` (the same text, even if it moved), `changed` (other words) or `new` (a new id, so ids are not always in text order). It also names the removed paragraphs; their ids are never used again.

Layers carry over to the next version, paragraph by paragraph:

- Syntax: an annotation is stale once its paragraph has other words. The result lists these under `Stale annotations` and in `stale`. A stale annotation takes no part in any check: send a new one with `syntax_put` and the new handle. A change of markup only, such as added emphasis, leaves the words alone, so the annotation stays current.
- Readings: a changed or removed paragraph is stale for a reading. The new version's reading drops the items in it and any item that names one of them, and the result lists each reader and paragraph under `Stale readings` and in `stale_readings`. The obligations of those paragraphs are open again: send the items with `reading_put` and the new handle.
- Intent sheet: see "Intent sheet".
- Findings: a finding present in both versions keeps its id and its decision. A finding decided `fixed` that the new text still produces opens again; the result says so under `Open again`.

## Words

The server fixes the words of each paragraph. A paragraph has an id: `p01`, `p02`, and so on. A word has a number within its paragraph, starting at 0. A punctuation mark is a word in this sense, though it does not count towards a word count. A contraction such as `don't` is two words, `do` and `n't`. A hyphenated compound is one word.

## Syntax annotations

A syntax annotation gives each word of a paragraph its lemma, part of speech, features, head and relation, as a Universal Dependencies treebank does. A reader makes it: a model session, a parser or a person. The reader has a name, such as `s1`: lower-case letters, digits and hyphens, starting with a letter. `intent` is not allowed as a name.

For each paragraph:

1. Call `words` for the paragraph's word table.
2. Write one row per word, in order, with the form exactly as the table has it. Do not correct a form or split a word differently.
3. Call `syntax_put` with the handle of the latest version, the paragraph id, the reader's name and the rows.
4. If the annotation is rejected, correct the rows that the findings name and send the whole annotation again.

The rows are CoNLL-U: ten columns separated by tabs (not spaces). They are the word's id within its sentence, the form, the lemma, the part of speech, `_`, the features or `_`, the id of the head, the relation, `_`, and `_`. A blank line ends a sentence, and ids restart at 1 in each sentence. The root has the head 0. A line that starts with `#` is a comment. A range line such as `2-3` may give the form of a two-word token.

```
1	It	it	PRON	_	_	4	nsubj	_	_
2	does	do	AUX	_	Mood=Ind|Tense=Pres|VerbForm=Fin	4	aux	_	_
3	n't	not	PART	_	_	4	advmod	_	_
4	follow	follow	VERB	_	VerbForm=Inf	0	root	_	_
5	.	.	PUNCT	_	_	4	punct	_	_
```

- The parts of speech are the 17 universal tags. The relations are the 37 universal relations plus the English subtypes, such as `nsubj:pass`, `aux:pass`, `obl:agent`, `acl:relcl`, `nmod:poss` and `compound:prt`.
- Give every verb and auxiliary `VerbForm`, and every finite verb `Tense`. Give every plural noun `Number=Plur`, and every comparative `Degree=Cmp`: the server uses both to raise questions.
- Where a careful reader could attach a word another way, record it in the last column: `Alt=<head>:<relation>:live`, or `remote` for an analysis that is possible but unlikely. An alternative gives one word one other head; with it, the sentence must still be a tree with one root.

An error rejects the annotation, and nothing is stored:

| Check | The rows must be such that |
|---|---|
| `SYN-ECHO` | each row has the form of its word, character for character |
| `SYN-COVER` | the rows cover every word of the paragraph, in order, once |
| `SYN-ROOT` | each sentence has exactly one root: one row with the head 0, and only that row has the relation `root`. An alternative does not change which word is the root |
| `SYN-CYCLE` | every head is another row of the same sentence, and the heads form no cycle. The head of an alternative is not a word below its own word |
| `SYN-LABEL` | every part of speech and relation is in the lists |

The findings of a rejected annotation have no id: they are not findings of the document. Text that is not CoNLL-U at all, such as rows with spaces for tabs, is a tool error that names each faulty line.

An accepted annotation may still carry warnings and notes. These are findings of the document, with ids, and `finding_set` records decisions about them.

| Check | Severity | Meaning |
|---|---|---|
| `SYN-LABEL` | note | a relation has an unlisted subtype; the checks read the relation without it |
| `SYN-FEAT` | warn | a verb or auxiliary lacks `VerbForm`, or a finite verb lacks `Tense` |
| `SYN-PUNCT` | warn | a punctuation mark is the head of a word |
| `SYN-ESCAPE` | warn | more than 2 words in 100 have the tag `X` or the relation `dep` |
| `SYN-NONPROJ` | note | an arc crosses another |
| `SYN-LONG` | note | a sentence has more than 60 words: its annotation is less reliable |

An accepted annotation replaces the reader's earlier annotation of that paragraph. A paragraph with no words, such as one that is a single code span, has no annotation. The result lists the obligations that the annotation adds: a `UNIT` for the head of each clause, and the question of each narrow form that the annotation tags in a listed way.

### Which annotation counts

A paragraph can have annotations by several readers. One is *in force*: the current annotation of the reader whose name sorts first. The style rules and the obligations read that one, and a result names it: `Syntax in force: s1 for p01, p02.` With an annotation in force, the paragraph's sentences are the annotation's, and a class member matches a word by its lemma too (`delved` matches `delve`); a member written with a tag, such as `leverage/VERB`, matches that lemma with that tag.

Where two readers give a word different heads, the finding `DIFF-ATTACH` (a note) names both: `The readers parser and s1 give the word "telescope" two heads: "man" (3) and "saw" (1).` Read the sentence both ways. If a reader could take it either way, rewrite it so that it has one structure. If one annotation is wrong, send it again.

### The parser

`syntax_parse` runs a statistical parser on one paragraph and stores its rows as the annotation of the reader `parser`; the result is that of `syntax_put`. The parser is optional: the owner sets the environment variable `BAROCO_PARSER` to the command of a Universal Dependencies parser, and without it the tool says that there is none. Parser rows need no model session, so they make a cheap first annotation and a second opinion.

### State

`doc_status` has a line per reader, for example `Layer syntax of the reader s1: stale for p02; absent for p03.` An annotation is `current` if it is a well-formed annotation of the paragraph's present words, and `stale` otherwise. `absent` means the reader annotated other paragraphs but not this one.

## Obligations

An obligation is a question that the server puts to a reader, at particular words of a paragraph. The server computes the obligations from the words, the lexicon's triggers and the syntax annotation in force, so a reader cannot leave a question out. `obligations` lists them, for the whole document or for the paragraphs and kinds you name.

| Kind | Raised by | Question | Answer |
|---|---|---|---|
| `UNIT` | every sentence with a word; with an annotation in force, also the head of every clause | what does it say, with what force, and who says it? | `units` |
| `REF` | a pronoun or demonstrative: `it`, `they`, `this`, `the former`; `that` and `one` are narrow | what does it refer to? | `reference` |
| `CONN` | a connective: `so`, `because`, `if`, `however`, `it follows that`; `for`, `as`, `before`, `after` and `until` are narrow | which relation does it signal, and between which units? | `relation` |
| `ATTR` | a reporting verb or frame: `argues`, `according to`, `on * 's account` | whose view is it, how far does it extend, and does the author endorse it? | `attribution` |
| `STANCE` | a word of assurance or a hedge: `surely`, `of course`, `perhaps`, `seems` | what in the text supports the marked claim? | `support` |
| `QUEST` | every sentence that ends in a question mark | is it a real question, and where does the text answer it? | `question` |
| `PROM` | a forward reference: `I will argue`, `below` | what does it promise, and where does the text deliver it? | `promise` |
| `BACK` | a back reference: `as noted`, `above`, `recall` | what does it point at? | `pointer` |
| `SCOPE` | a sentence with two or more scope-bearing items: `every`, `no one`, `not`, `must`, `if`, `a` | which takes scope over which? | `order` |
| `MODAL` | a modal word: `must`, `may`, `can`, `have to`, `necessarily` | which kind of modality? | `modality` |
| `QUANT` | a quantifier: `every`, `all`, `no`, `most`, `a few`, `almost all` | how many, and of which things? | `quantity` |
| `NEGC` | a negation followed by a correction: `not ..., but ...`; `not ... — ...`; `not .... Rather, ...` | was the denied claim ever put forward, and where? | `denial` |
| `TERM` | the first use of a technical term: a word with the register `technical` | in which sense does the text use it? | `sense` |
| `DEF` | with an annotation in force, a singular noun phrase with `the` whose noun has not been mentioned before: `the door` | what makes it definite? | `definiteness` |
| `CMP` | a comparative with no `than` after it in its sentence: `the new tool is better` | compared with what? | `standard` |
| `EX` | a form that introduces an example: `for example`, `such as`, `consider` | which general claim is it an example of? | `instance` |
| `QUOTE` | a quotation: words between double quotation marks, or a block quotation | who is quoted? | `source` |
| `CITE` | a sentence with one or more citations: `The result is robust [@smith2020].` | which claim do the citations support? | `claim` |
| `RANGE` | `from` with a later `to` in the same sentence: `from startups to banks` | which scale joins the two ends? | `scale` |

An obligation has the id `O:<paragraph>:<KIND>:<first word>`, for example `O:p01:CONN:6`, its words in `span`, and its question as text. One line of the result has all three: `O:p01:CONN:6 [6, 7) Which relation does "So" signal, and between which units?`

- Kinds do not hide each other: `it follows that` raises a `CONN`, and its `it` raises a `REF`. `for example` raises an `EX` and a `CONN`.
- Narrow forms: a narrow form such as `that` raises a question only where an annotation in force gives its word a listed part of speech. Every other occurrence is counted: `Places where a narrow form raised no obligation: 3 (REF that 1, CONN before 2).`
- `UNIT`: with an annotation in force, the head of each clause raises a `UNIT` at its word, and any unit that contains that word answers it.
- `SCOPE`: an item is a match of a `SCOPE`, `MODAL` or `QUANT` form; the three lists match as one and the longest match wins, so `a few` and `no one` are single items. `a`, `an` and `some` are weak: a sentence whose items are all weak raises nothing. The question numbers each item by its first word: `Which takes scope over which: "Every" (0), "a" (3)?`
- `QUANT`: with an annotation in force, a bare plural subject of a present-tense clause also raises one: `dogs bark` does not say how many dogs.
- `NEGC`: the negations are `not`, `n't`, `never` and `no`; the correction forms are `but`, `rather`, `instead`, a dash and a semicolon. The correction is in the negation's sentence or is the first word of the next, with no other negation or correction between. The obligation spans from the one to the other.
- `TERM`: the first use of each technical term in the document raises one; with an annotation, the lemma identifies the term, so `premises` is a use of `premise`. If the lexicon gives the term senses, *every* use raises one, and the question names the senses.
- `DEF`: the noun is a singular common noun with the determiner `the`, and no earlier word of the document has its form or its lemma. A plural form does not count as a mention.
- `CMP`: the comparatives are lexicon forms (`more`, `less`, `better`) and, with an annotation, any word with `Degree=Cmp` (`faster`). A comparative raises nothing if the next comparative-or-`than` after it in the sentence is `than`.
- `CITE`: a citation between two words belongs to their sentence. Between sentences, a bracketed citation belongs to the sentence before it and a bare key to the sentence after.
- `TERM` and `DEF` depend on earlier paragraphs, while every other obligation depends only on its own paragraph, so its id is stable when other paragraphs change.

Some patterns fire where the question does not apply: `consider the offer`, `more or less`, `on the other hand`, `from here it is easy to see`, quotation marks around a mentioned word. Answer those with a reason for no answer (see "Readings").

## Readings

A reading says what a reader takes the text to say: chains (the things the text refers to, and where it mentions them), units (stretches of one paragraph that each do one thing), an answer to every obligation, an argument map, and a gist. Report what a careful reader takes the words to say. Do not repair the text.

1. Call `obligations` for the questions and `words` for the word numbers.
2. Call `reading_put` with the reader's record and some sections. Send units before the answers that name them, or in the same call.
3. Read the result. If the reading is rejected, correct what the findings name and send those sections again. If it is accepted, the result names the paragraphs that the reading reads (those where it has a unit or an answer) and lists the obligations in them that are still open.
4. Send more sections until nothing is open in the paragraphs you read. An item replaces the stored item with the same id; `remove` deletes stored items by id.

```json
{"reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
 "chains": [{"id": "e1", "label": "the first cause", "kind": "abstract",
             "mentions": [{"para": "p01", "span": [16, 17]}, {"para": "p01", "span": [21, 22]}]}],
 "units": [{"id": "u1", "para": "p01", "span": [0, 5], "force": "assert", "holder": "author", "ctx": "root"},
           {"id": "u2", "para": "p01", "span": [7, 14], "force": "assert", "holder": "author", "ctx": "root"}],
 "answers": {"O:p01:CONN:6": {"type": "inference", "from": ["u1"], "to": "u2", "mode": "deductive"},
             "O:p01:REF:21": {"type": "bound", "ante": {"para": "p01", "span": [16, 17]}}},
 "gist": {"thesis": "u4", "supports": ["u1", "u3"], "unargued": ["u1", "u3"]}}
```

- The reader's record has four fields. `id` is a name such as `b1`. `role` is `blind`, `author`, `syntax`, `formaliser`, `parser` or `human`. `independence` is `fresh` (a new context that saw only the text, the words and the syntax annotations), `shared` (the drafting session) or `tool`. `saw` lists what the reader was shown, from `text`, `words`, `syntax`, `intent`, `readings`, `findings`, `versions` and `files`. The caller declares all of this, and the server cannot check it.
- A place is `{"para": "p01", "span": [16, 17]}`: the words from the first number up to, but not including, the second.
- A chain has `id`, `label`, `kind` (`person`, `group`, `object`, `place`, `event`, `abstract`, `claim`, `text`, `other`) and `mentions` (places). A pronoun whose answer names the chain need not be listed among the mentions.
- A unit has `id`, `para`, `span`, `force` (`assert`, `suppose`, `define`, `stipulate`, `question`, `direct`, `promise`, `recall`, `concede`, `deny`, `report`, `exemplify`, `quote`, `meta`, `aside`), `holder` (`author`, `reader`, `hypothetical`, `common`, or the id of an opponent or source) and `ctx` (`root`, or the id of the supposition it falls under). A `report` unit also has `endorse`: `yes`, `no`, `neutral` or `unclear`. It may list the propositions it expresses in `props`. Every sentence needs a unit, and two units may share words only if one contains the other.
- Ids are a letter followed by letters, digits, `-` and `_`. `root` and `outside` are reserved. A chain and a unit cannot share an id.
- Holders: for a person or a source, use the citation key that the text gives, or else the last name in lower case (`smith`). Two readings treat holders as the same only if the names match.
- The gist has `thesis` (a unit id, or `null`), `supports` and `unargued` (lists of unit ids).

### Answers

| Kind | Answer |
|---|---|
| `UNIT` | no entry in `answers`: a unit that contains a word of the sentence, or the head of the clause, answers it |
| `REF` | `{"type": "chain", "chain": "e1"}`; `{"type": "bound", "ante": <place>}` for a word bound by a quantifier phrase; `{"type": "discourse", "range": <place>}` for a word that points at a stretch of text; `{"type": "expletive"}`; `{"type": "generic"}`. The first three may add `"cataphoric": true` |
| `CONN` | `{"type": "inference", "from": [<unit ids>], "to": <unit id>, "mode": "deductive"}`, with the mode `deductive` or `defeasible`; `{"type": <relation>, "from": [<sides>], "to": <side>}` for any other relation, where a side is a unit id or a place; `{"type": "none"}` |
| `ATTR` | `{"holder": <holder>, "extent": <place>, "endorse": "yes"}`, with `yes`, `no`, `neutral` or `unclear` |
| `STANCE` | `{"support": [<unit ids>]}`; an empty list says that nothing in the text supports the claim |
| `QUEST` | `{"type": "open", "answer": <unit id or null>}`; `{"type": "rhetorical", "asserts": <unit id>}` |
| `PROM` | `{"gloss": "...", "delivered": <unit id, "outside" or null>}` |
| `BACK` | `{"target": <unit id, place or null>}` |
| `SCOPE` | `{"order": [0, 3]}`: two or more of the obligation's items, each by the number of its first word, from widest scope to narrowest. An item left out takes no part |
| `MODAL` | `{"modality": "deontic"}`, with `epistemic` (what is so, for all the speaker knows), `deontic` (what a rule or duty requires or permits), `alethic` (what is necessary or possible in itself), `ability` (what someone or something can do) or `other` |
| `QUANT` | `{"force": "all", "domain": "events"}`, with the force `all`, `most`, `typical` (the normal members, with exceptions), `some` (at least one) or `kind` (the kind as a whole, not its members); the domain is what the word ranges over, in your words |
| `NEGC` | `{"claim": <unit id or null>}`: the unit that puts forward the claim being denied. `null` says that no unit does: nobody holds the denied claim |
| `TERM` | `{"type": "defined", "unit": <unit id>}` for a term that a unit defines; `{"type": "background"}` for a term the text takes as known; `{"type": "sense", "sense": <sense id>}` for one of the senses the lexicon gives the term |
| `DEF` | `{"type": "unique"}` for a phrase that presupposes exactly one such thing (`the sun`); `{"type": "bridging", "anchor": <place>}` for a thing that earlier words bring with them (a house brings `the door`); `{"type": "familiar"}` for a thing the reader already knows |
| `CMP` | `{"standard": <place>}` if words of the text name the standard of comparison; otherwise `{"standard": "the old tool"}`, in your words |
| `EX` | `{"general": <unit id or null>}`: the unit with the general claim. `null` says that no unit has it |
| `QUOTE` | `{"source": "smith2020"}`: the citation key of the source. `null` says that the text names none |
| `CITE` | `{"claim": <unit id or null>}`: the unit with the claim that the citations support. `null` says that they support no claim of the text |
| `RANGE` | `{"scale": "time"}`: the scale that joins the two ends, in your words (`from 1990 to 2000`). `null` says that none does: the ends are just two things |

- Relations: `inference` (the text offers the first as a reason to accept the second), `explanation` (the text says why the second is so, taking it as given), `condition`, `concession`, `contrast`, `temporal`, `purpose`, `elaboration`, `instance` (the first is an example of the second), `restatement`, `alternative`, `addition` and `none`.
- Alternatives: where a careful reader could answer differently, put the second answer in `alts`, with `"status": "live"`, or `"remote"` if it is possible but unlikely, and optionally a reason in `why`. The primary answer is the more probable one.
- Say when you found nothing: a field that can be `null` must still be present.
- No answer: if the question does not apply, answer `{"na": "other-sense"}` (the form means something else here) or `{"na": "quoted"}` (the form is inside quoted words). `CONN` and `QUEST` take `quoted` only: a connective with another sense has the relation `none`. Use `other-sense` for a `SCOPE` with fewer than two real scope-bearers, a `NEGC` whose following words do not correct a denial (`not only ... but also`), a `TERM` that is not the technical term there, and a `RANGE` that is not a range.

### The argument map

`map` holds the argument map: what the text argues, stated in your words.

```json
"map": {"props": {"P1": {"gloss": "Each event has some cause.", "kind": "claim"},
                  "C1": {"gloss": "One thing caused each event."}},
        "steps": [{"id": "s1", "prems": ["P1"], "concl": "C1", "mode": "deductive",
                   "marker": "O:p01:CONN:6", "ctx": "root"}],
        "attacks": [{"id": "a1", "src": "s2", "tgt": "s1", "how": "undercut"}],
        "thesis": "C1"}
```

- A proposition has an id, a gloss and a kind: `claim` (the default), `definition`, `observation`, `value` or `other`. A unit lists the propositions it expresses in its `props`.
- A step offers its premises as reasons for its conclusion. Its `mode` is `deductive` (the text presents the conclusion as following of necessity) or `defeasible` (the text presents support). Its `marker` is the `CONN` obligation that the reading answers with an inference: the connective that signals the step. A step the text does not signal has `"marker": null`; the field is required. Two steps may share a marker. Its `ctx` is `root` or the id of a `suppose` unit. It may have a scheme (see "Schemes").
- An attack says that step `src` attacks step `tgt`: it denies the conclusion (`rebut`), denies that the premises support the conclusion (`undercut`), or denies a premise (`undermine`, with the premise in `on`). Only an undermining attack has `on`, and its premise must be one that no step argues for. To deny a premise that a step argues for, attack that step.
- The thesis is one proposition.
- Send an `inference` answer before the step that uses its obligation as a marker, or in the same call. In a reading with a map, every inference needs at least one step; otherwise the reading has the finding `READ-INFER-NOSTEP`.

### What comes back

A reading with an error is rejected and not stored:

| Check | The error |
|---|---|
| `READ-WF-ID` | an id names two things |
| `READ-WF-RESOLVE` | a name that the reading does not have (a unit, chain, proposition or step); a marker that is not an inference of the reading; a slot for a proposition that is not a premise of its step; a critical question that the step's scheme lacks; a form for a proposition the map lacks; a lexical-map entry for a symbol the signature lacks |
| `READ-WF-SPAN` | words that the paragraph does not have |
| `READ-WF-CTX` | a context that is not an earlier supposition |
| `READ-WF-ATTACK` | an attack whose shape does not fit its kind |
| `READ-WF-READER` | a `fresh` reader that saw more than a blind packet shows |
| `READ-WF-SIG`, `READ-WF-FORM`, `READ-WF-LEX` | a fault in the forms (see "Forms") |
| `READ-COVER` | two units that overlap without one containing the other |
| `OBL-ANTE` | an antecedent after its word, in an answer without `"cataphoric": true` |
| `OBL-ORDER` | a scope order that names a word which starts no item of its obligation |
| `OBL-SENSE` | a sense that the lexicon does not give the term |

An answer to an obligation that does not exist is only a warning (`OBL-UNKNOWN`): correct the id or remove the answer.

An accepted reading can still have findings, which `report` lists as tier T2, in the paragraphs the reading reads: a sentence or clause with no unit (`READ-COVER`), an unanswered obligation (`OBL-OPEN`), and an inference with no step (`READ-INFER-NOSTEP`).

`doc_status` has a line per reader, for example `Layer reading of the reader b1: open for p02; absent for p03.` A paragraph is `open` while one of its obligations is unanswered, and `absent` if the reading has nothing in it, which is not a fault: a reader may read part of a document.

### The map in Argdown

`report` with the format `argdown` returns the argument map of each reading as an Argdown document (argdown.org), and no findings. Use it to view a map in a tool that draws Argdown.

```
# Argument maps of essay-3f9a@v001

## Reader b1

[b1 P1]: Each event has some cause.

[b1 C1]: One thing caused each event.

[b1 C1] #thesis

<b1 s1>

(1) [b1 P1]
--
deductive
--
(2) [b1 C1]
```

A proposition is a statement titled with the reader's name and its id. The thesis carries the tag `#thesis`. A step is an argument with its premises, its mode and its conclusion. An attack is a relation under the attacking step: `->` to the conclusion it rebuts or the premise it undermines, `_>` to the step it undercuts. Verdicts and labels are not in the document: it is the map as the reader gave it.

## Forms

`forms` holds the forms of the map's propositions: what each proposition says, in first-order logic. The validity checks read them. The topic `formalise` is the protocol for writing them.

```json
"forms": {"sig": {"preds": {"Event": {"arity": 1, "say": "{0} is an event"},
                            "Causes": {"arity": 2, "say": "{0} caused {1}"}},
                  "consts": {"socrates": {"say": "Socrates"}}},
          "props": {"P1": {"form": "all e. Event(e) -> ex c. Causes(c, e)",
                           "alts": [{"form": "ex c. all e. Event(e) -> Causes(c, e)",
                                     "status": "live", "why": "the next sentence needs this reading"}],
                           "liberties": ["tense-dropped"],
                           "lex": [{"sym": "Event", "para": "p01", "span": [1, 2]},
                                   {"sym": "Causes", "para": "p01", "span": [2, 5]}]},
                    "P9": {"form": null, "reason": "The sentence is about what a person believes."}},
          "bridges": {"s1": ["ex c. all e. (ex d. Causes(d, e)) -> Causes(c, e)"]}}
```

### The signature

The signature declares every symbol. A predicate has an `arity` and a template that says it in English, with `{0}` for the first argument; the template must have a place for each argument and no others. A constant has the words that name its thing. A symbol is an ASCII letter followed by ASCII letters, digits and `_`, and is either a predicate or a constant, not both. `all`, `ex`, `box`, `dia`, `true` and `false` are reserved.

### Syntax

A form is written in ASCII, with the following syntax.

| Syntax | Meaning |
|---|---|
| `~A` | not |
| `A & B`, `A \| B` | and, or |
| `A -> B`, `A <-> B` | if … then; if and only if |
| `all x. A`, `ex x. A` | for every x; for some x. `all x, y. A` binds two variables |
| `P(a, b)`, `Rain` | a predicate with its terms; a predicate with no arguments |
| `a = b`, `a != b`, `true`, `false` | identity, its denial, and the constants |

The operators are listed from tightest-binding to loosest. The body of a quantifier extends as far right as it can, so bracket a quantified formula if a connective follows it. A term is a variable bound by an enclosing quantifier, or a constant of the signature.

### Modal forms

A modality is one sense of "necessary" and "possible", such as what someone knows or what a rule requires. Declare it in the signature with a name, a frame condition and two templates, each with the single place `{0}`:

```json
"modals": {"know": {"frame": "S5", "box": "the author knows that {0}", "dia": "for all that the author knows, {0}"}}
```

`box[know] Rain` says that it is necessary, in the sense `know`, that it rains; `dia[know] Rain` that it is possible. An operator without a name uses the signature's first modality in name order. "Validity checks" lists the frame conditions (`K`, `T`, `S4`, `S5`, `KD45`) and what each assumes.

### Other fields

Besides its form, a proposition can have these fields:

- `alts`: other forms that a careful reader could give the words, each `live` or `remote`. Give one for each live alternative among your answers.
- `liberties`: the simplifications the form makes. The list is closed: `tense-dropped`, `domain-restricted`, `generic-as-universal`, `conditional-as-material`, `donkey-as-universal`, `definite-as-unique-existential`, `definite-as-constant`, `plural-as-distributive`, `event-reified`, `attitude-as-atom`, `vague-as-sharp`, `or-as-inclusive`, `or-as-exclusive`, `modal-dropped`, or `{"other": "<a note that says which>"}`. Every verdict lists the liberties it rests on.
- `lex`, the lexical map: for each symbol of the form and of its alternatives, the words that express it. Those words must lie in a unit that expresses the proposition (name the proposition in that unit's `props`). A symbol that no words express is implicit: `{"sym": "Before", "implicit": true}`.
- A proposition that you cannot state in this language has `"form": null` and a `reason`, and nothing else. Do not give a form that says something different.

### Bridge premises

`bridges` lists, for a step id, premises that the text does not state but that the step seems to need. Offer one for a step with the finding `LOG-GAP`, if you can see what the author takes for granted; `check` then says what each does to the gap. Do not offer the step's conclusion, or the conditional from its premises to its conclusion: those close any gap trivially. Bridge premises need no lexical map.

### Merging

A symbol replaces the stored symbol of the same name, and a proposition's form replaces its stored form. A step's bridge premises replace its stored ones, and an empty list removes them. Removing a proposition or a step (with `remove`) removes its form or its bridge premises.

### Errors

These errors reject the reading:

| Check | The error |
|---|---|
| `READ-WF-SIG` | a symbol that is both a predicate and a constant; a template without exactly one place per argument |
| `READ-WF-FORM` | text that is not a form of the language for this signature. The finding says what is wrong and at which character, counting from 0 |
| `READ-WF-LEX` | a symbol of a form with no entry in the lexical map; an entry whose words are in no unit that expresses the proposition |

## Schemes

A step can have a scheme: the pattern of reasoning it follows. Give the scheme's name in `scheme`, and in `slots` the role that each premise plays.

```json
{"id": "s1", "prems": ["E", "S"], "concl": "C", "mode": "defeasible", "marker": "O:p01:CONN:12",
 "ctx": "root", "scheme": "expert", "slots": {"E": "expert", "S": "said"}}
```

| Scheme | The step argues | Necessary slots | Other slots |
|---|---|---|---|
| `deduction` | the conclusion follows from the premises of necessity | none | `premise`, `general`, `instance`, `condition`, `definition` |
| `definition` | the conclusion follows from what a term means | `definition` | `premise` |
| `example` | from examples to a general claim | `case` | `result`, `cause`, `principle`, `general` |
| `practical` | from a goal and a means to an action | `goal`, `means` | `problem`, `feasible`, `who`, `limit`, `needs` |
| `abduction` | from what somebody observed to its best explanation | `observed`, `rival` | `explanation`, `principle`, `general` |
| `track-record` | from past work to the ability to do new work | `past-work` | `self-assessment`, `similarity` |
| `expert` | from what an expert said | `expert`, `said` | `access` |
| `cause` | from a cause to its effect | `cause` | `effect`, `condition`, `limit`, `general` |
| `analogy` | from a similar case | `source`, `target`, `similarity` | none |
| `requirement` | from what a task needs and what somebody provides | `needs`, `provides` | `limit`, `general` |
| `counterexample` | from a case against a general claim | `case`, `general` | none |
| `perception` | from what somebody perceived | `perceived` | `access`, `condition` |
| `testimony` | from what a witness said | `said` | `witness`, `access` |
| `sign` | from a sign of something | `sign` | `general` |
| `rule` | from a rule and its condition | `condition` | `general` |

- The scheme is optional, and a step without one gets no slot checks. Give a scheme when the text shows the pattern, not because it would make the argument good.
- Every premise of a step with a scheme fills one slot of that scheme. A premise with no slot, or with another scheme's slot, is the finding `ARG-SHAPE`.
- If no premise fills a necessary slot, the argument needs a premise that the text does not state, and tier T3 reports `ARG-SLOT-OPEN`. Do not invent a premise to fill a slot.
- A step has at most six premises. A step with more is really several: some of its premises support an intermediate claim.

A scheme has critical questions: what a careful reader asks of a step that follows it. (`deduction`, `definition` and `rule` have none.) Raise a question about a step by its number, in the step's `raised` field: `"raised": [2, 5]`.

| Scheme | Number | Critical question | The attack that it brings |
|---|---|---|---|
| `example` | 1 | Is the example true? | `undermine` |
| `example` | 2 | Is the example typical of the things that the general claim is about? | `undercut` |
| `example` | 3 | Are there enough examples? | `undercut` |
| `example` | 4 | Are there counterexamples? | `rebut` |
| `example` | 5 | Did special circumstances make the example work? | `undercut` |
| `practical` | 1 | Is the action possible? | `undermine` |
| `practical` | 2 | Do other actions reach the goal? | `undercut` |
| `practical` | 3 | Is this action the best of them? | `undercut` |
| `practical` | 4 | Does the goal conflict with other goals? | `rebut` |
| `practical` | 5 | What are the side effects and the costs of the action? | `rebut` |
| `abduction` | 1 | Does the explanation account for what was observed? | `undercut` |
| `abduction` | 2 | Is another explanation better, or as good? | `rebut` |
| `abduction` | 3 | How thorough was the search for other explanations? | `undercut` |
| `abduction` | 4 | Is it better to wait for more evidence? | `undercut` |
| `track-record` | 1 | Is the past work relevant to the new task? | `undercut` |
| `track-record` | 2 | Can somebody else verify the record? | `undermine` |
| `track-record` | 3 | Does the new task need something that the record does not show? | `undercut` |
| `expert` | 1 | Is the source an expert? | `undermine` |
| `expert` | 2 | Is the source an expert in the field of the claim? | `undercut` |
| `expert` | 3 | What exactly did the source say? | `undermine` |
| `expert` | 4 | Is the source reliable and without bias? | `undercut` |
| `expert` | 5 | Do other experts agree? | `rebut` |
| `expert` | 6 | Does what the source said rest on evidence? | `undercut` |
| `cause` | 1 | How strong is the causal link? | `undercut` |
| `cause` | 2 | Is the evidence for the causal link good enough? | `undermine` |
| `cause` | 3 | Can other factors interfere? | `undercut` |
| `analogy` | 1 | Are the two cases alike in the respects that matter? | `undercut` |
| `analogy` | 2 | Is there a relevant difference between the two cases? | `undercut` |
| `analogy` | 3 | Is there another analogy with the opposite conclusion? | `rebut` |
| `requirement` | 1 | Is the list of the needs complete? | `undercut` |
| `requirement` | 2 | Is each thing that is provided shown? | `undermine` |
| `requirement` | 3 | Do others provide the same? | `rebut` |
| `counterexample` | 1 | Is the counterexample real? | `undermine` |
| `counterexample` | 2 | Is the counterexample in the scope of the general claim? | `undercut` |
| `counterexample` | 3 | Can a small change of the general claim leave the counterexample out? | `rebut` |
| `perception` | 1 | Was the perceiver in a position to perceive it? | `undermine` |
| `perception` | 2 | Can the perception be a mistake? | `undercut` |
| `testimony` | 1 | Was the witness in a position to know? | `undermine` |
| `testimony` | 2 | Is the witness honest, with no reason to deceive? | `undercut` |
| `testimony` | 3 | Does the testimony agree with the other evidence? | `rebut` |
| `sign` | 1 | Is the sign reliable for this conclusion? | `undercut` |
| `sign` | 2 | Does the sign have another cause? | `rebut` |

- Raise a question only if the text leaves it open *and* the answer matters to the conclusion. If you raise them all, every step falls and the result says nothing. Never raise one that the text answers.
- A question brings an attack on a premise (`undermine`), on the inference (`undercut`) or on the conclusion (`rebut`).
- A question raised about one of the author's steps is the finding `ARG-CQ` at tier T3, and in the second labelling of the steps it takes that step out (see "Coherence checks").

## Blind reader

A blind reader has the text and nothing else, so its reading shows what the words say to a careful reader. The drafting session cannot make this reading itself. It starts a new agent, and gives it the document handle and the task of reading blind. The new agent sees no other text about the document and calls only `guide`, `blind_packet`, `words`, `obligations` and `reading_put`. Its protocol is the topic `read-blind`.

1. `blind_packet` with the handle. The packet has the reader's record with a new name such as `b1`, the protocol, and the first paragraphs with their word tables and obligations. Without `paras`, these are the opening paragraphs up to about 500 words.
2. `reading_put` with the reader's record and the reading of those paragraphs: chains, units with their propositions, answers and the argument map. The reader sends sections until no obligation of those paragraphs is open.
3. `blind_packet` again for the later paragraphs, as the packet says: with the reader's name in `reader` and the next paragraphs in `paras`. This packet begins at its first paragraph, since the reader already has the text before it.

- The level `syntax` adds the rows of the annotation in force for each paragraph to be read. Row ids start at 1 in each sentence; they are not word numbers.
- For a new reader with `paras`, the packet has the text from the start of the document to the last of those paragraphs. Earlier paragraphs that are not to be read are context: text only.
- A packet never contains the intent sheet, another reading, a finding, an earlier version or a file path. HTML comments of the author and comments of a syntax reader are stripped.
- Every call without `reader` creates a new reader. After a revision, a new agent with a new name makes the next blind reading.

## Intent sheet

The intent sheet is the author's own statement of what the text is meant to say. Only the author's side provides it, and a blind reader never sees it. Record it *before* the blind reading, so that it says what you mean and not what a reader found.

```json
{"thesis": {"gloss": "Something existed before each other thing.", "at": {"para": "p01", "span": [28, 33]}},
 "claims": [{"id": "c1", "gloss": "Each event has a cause.", "at": {"para": "p01", "span": [0, 5]}},
            {"id": "c2", "gloss": "One thing caused each event.", "supported_by": ["c1"], "at": null}],
 "referents": {"O:p01:REF:21": {"para": "p01", "span": [16, 17]}},
 "opponents": [{"id": "humean", "paras": ["p04", "p05"]}],
 "terms": {"first cause": "the thing that caused each event"}}
```

Every part is optional. Each call sends the whole sheet, which replaces the stored one.

- `thesis`: the thesis in your words (`gloss`) and the words of the text that state it (`at`), or `null`.
- `claims`: each claim in your words, with the words that make it, if any. Give a claim an `id` if another names it in `supported_by`. Where a claim and all its supports have places, `diff` compares that support with the steps of a reader's map.
- `referents`: what a word refers to, for words a reader might take more than one way. The key is a `REF` obligation id (`obligations` with the kind `REF` lists them).
- `opponents`: someone whose view the text presents but does not hold, with the paragraphs that present it.
- `terms`: a note on the sense of a term, in lower case.

A sheet with an error is not stored. `READ-INTENT-ID` reports an id used twice. `READ-INTENT-RESOLVE` reports a support that is not a claim of the sheet, or a paragraph or obligation that the document lacks. `READ-INTENT-SPAN` reports words that the document lacks.

The next version inherits the sheet. In a paragraph whose text changed, a thesis or claim keeps its gloss but loses its place, and a referent is dropped. `doc_revise` lists those paragraphs under `Stale paragraphs of the intent sheet`: send the sheet again with places in the new text. `doc_status` and `report` summarise the sheet, for example `Intent sheet: a thesis, 2 claims, 1 referent, 0 opponents, 0 terms.`

## Comparison

`diff` shows where two readers take the text differently, and where a reader does not take it as the author intends. Call it after the blind reading, with `a: "intent"` and the blind reader's name in `b`, or with the names of two readers.

| Kind | The two sides agree if |
|---|---|
| `REF` | both give the same type that names no words (`expletive`, `generic`), or the words their answers depend on overlap. For a chain, those words are its nearest mention before the obligation's word, or after it for a cataphoric reference |
| `CONN` | both give the same relation |
| `ATTR` | both give the same holder and endorsement, and their extents overlap by at least 0.8 of the longer |
| `QUEST` | both give the same type: `open` or `rhetorical` |
| `SCOPE` | both give the same order of the same items |
| `MODAL` | both give the same kind of modality |
| `UNIT` | two units that overlap by at least half of the longer have the same force and holder |
| `STEP` | the two conclusions are at aligned units, and so are the two sets of premises |
| `THESIS` | the two thesis units overlap by at least half of the longer, or neither reader names a thesis |

- A reason for no answer agrees only with the same reason. The other kinds of obligation are not compared.
- Two steps are compared only if their conclusions are at aligned units, so give each unit its propositions in `props`. A premise that no unit expresses is not in the text and aligns with nothing.
- Against the intent sheet, the comparison covers the thesis, each referent, each claim that has a place, the support of a claim (as a `STEP`), and each opponent's paragraphs, where at least one unit must have a holder other than the author.

Where the two sides differ, the result has a finding `DIFF-<KIND>` that says what each side gave. An answer with a live alternative is a finding of the same check, resting on that one reading: the reader is saying that the words are open. A unit with no aligned counterpart is counted but is not a finding.

```
Comparison of the intent sheet and the reading of b1.
Agreement: REF 1 of 2, UNIT 2 of 2, THESIS 0 of 1.
Contested: 2 findings.
F-0001 DIFF-REF warn p02 [3, 4) "this": The intent sheet and the reader b1 do not agree about the answer to O:p02:REF:3. The intent sheet: p01 [3, 8) "the mind is a machine". The reader b1: the part of the text p01 [9, 20) "On Smith's account, it follows that thought is computation". Differences: referent. Readers: b1.
```

`report` includes the findings of every comparison of the version: the intent sheet against each reading, and each pair of readings. Its section "Comparisons" gives the agreement of each.

Start with the `corroborated` findings. For each finding, read the words first. If a reading is wrong, correct it or set `reading-error`. If the words really can say both things, revise the text.

## Coherence checks

`check` with the tiers `["T3"]` tests whether the text is coherent for a given kind of reader, on the assumption that this reader takes the text the way the reading says. Give it the handle and the reader's name. `profile` names the assumed reader: `specialist` (the default), `layperson` or `sceptic`. The checks walk through the units in text order, as a reader would; `reader_state` shows what such a reader holds at any unit.

A reading with an unanswered obligation blocks the tier for that paragraph: the result says `Not checked: p02 (1 open obligation).` and reports nothing at its words. Answer everything with `reading_put` and call `check` again. A malformed reading takes no part at all.

| Check | Severity | The finding | Its words |
|---|---|---|---|
| `READ-TERM-UNDEF` | error | the text uses a technical term that no unit defines and that is not in the profile's background | the first use of the term |
| `READ-TERM-LATE` | warn | the text uses a technical term that is not in the profile's background, and defines it only after that use | the first use of the term |
| `READ-TERM-CIRC` | error | definitions form a circle: each term's definition uses another term of the circle | the first of these definitions |
| `READ-TERM-REDEF` | warn | a unit defines a term again, differently from the first definition | the second definition |
| `READ-REF-NONE` | error | a word refers to a chain that has no mention before it (or, for a cataphoric reference, none after it) | the word |
| `READ-PROM-UNPAID` | warn | the text makes a promise that no unit delivers. A promise delivered elsewhere (`outside`) is fine | the words of the promise |
| `READ-BACK-MISSING` | error | the text points back, and the reader found nothing there | the words of the back reference |
| `READ-QUEST-OPEN` | warn | the text asks a real question that no unit answers | the question |
| `READ-CLAIM-BARE` | warn for the thesis or a premise of a step; note otherwise | the author asserts a proposition with no ground, and the profile does not accept a claim on the author's word alone | the first unit that asserts it |
| `READ-THESIS-NONE` | warn | the reader gave a gist or a map, and neither names a thesis | the whole document |
| `READ-ORPHAN` | note | an ungrounded claim of the author is in no step of the map and is not the thesis | the first unit that asserts it |
| `READ-INFER-UNMARKED` | note | a step with a premise has no marker: no connective signals the inference | the unit that draws the conclusion |
| `READ-MARK-NOINFER` | warn | the reader takes a connective to signal an inference, but finds no premise for it | the connective |
| `READ-PREM-LATE` | note | a premise is first stated after the sentence that draws the conclusion from it | the first unit of the premise |
| `READ-SUPP-OPEN` | warn | no step outside a supposition draws a conclusion from what it contains, or the supposition is still open when the text ends | the unit of the supposition |
| `READ-SUPP-LEAK` | error | after a supposition, the author asserts outright a proposition that the text has only inside it | the first unit that asserts it |
| `READ-OBJ-OPEN` | warn | an opponent's step attacks a step of the author, and the author neither attacks the objection nor concedes its point | the unit that states the objection |
| `READ-ATTR-UNCLEAR` | warn | a unit reports another holder's view, and the reader cannot tell whether the author shares it (`endorse: unclear`) | the unit |
| `READ-COMMIT-CLASH` | error | the author is committed to a proposition and to its denial, both outside any supposition; or the logic refutes the author's commitments taken together | the later of the two units; for the logic, the last unit that makes one of the commitments |
| `READ-BACKGROUND` | note | not a fault: the background terms of the profile that the text relies on | the whole document |
| `ARG-SHAPE` | warn | a step is malformed: a premise fills no slot of the step's scheme, or fills a slot the scheme lacks, or the step has more than six premises | the unit that draws the conclusion |
| `ARG-SLOT-OPEN` | warn | a step of the author has a scheme, and no premise fills a slot the scheme needs: the argument needs a premise the text does not state | the unit that draws the conclusion |
| `ARG-CQ` | warn | the reader raises a critical question about a step of the author, and the text leaves it open | the unit that draws the conclusion |
| `ARG-THIN` | warn | a step of the author has thin support: it generalises from one or two examples, or the text only promises to show one of its premises | the unit that draws the conclusion |
| `ARG-BARE` | note | an argument of the author rests on the author's word alone: nothing under its last step has a source, an example or a definition, or is common knowledge or a supposition | the unit that draws the conclusion of the last step |
| `ARG-STRICT-UNPROVED` | note | the text presents a step as necessary, the step has no proof of validity, and an attack on its conclusion or its inference therefore takes effect | the unit that draws the conclusion |
| `ARG-THESIS-OUT` | error if the thesis is out; warn if it is undecided, or if only the reader's critical questions take it out | the text does not establish its thesis for this profile | the first unit of the author that expresses the thesis |

```
Checks of tier T3 on the reading of b1, for the profile sceptic.
The reading has units or answers for each paragraph.
Checks: READ-TERM-UNDEF, READ-TERM-LATE, READ-TERM-CIRC, READ-TERM-REDEF, ...
Found: 1 finding.
F-0001 READ-TERM-LATE warn p01 [1, 2) "machine": The text uses the term "machine" here, and it defines the term later, in the unit d9: p02 [22, 30) "A machine is a device that someone made". Readers: b1.
Repairs:
- READ-TERM-LATE: Move the definition before the first use of the term. Say at the first use that the definition comes later.
```

The `Checks` line lists what the tier covers, so a result with no findings still says what was checked. The lines after `Repairs:` say what an author can do about each check that has a finding.

What a reader must record for the checks to work:

- Terms: the checks read the answer to each `TERM`. A term is defined at a use if a defining unit starts at or before that use, so a sentence that defines a term as it introduces it is in time. A definition *uses* a term if its unit's words contain it. Two definitions of a term are the same if their units express propositions with the same glosses or, lacking propositions, have the same words.
- References, promises, back references and questions: the checks read the first answer to each `REF`, `PROM`, `BACK` and `QUEST`. List every mention of a chain, and set `cataphoric` for a word that refers forward. A reference with a live alternative is reported as `DIFF-REF`, not here.
- Claims: give each unit its propositions in `props`, and give the steps. A claim is a proposition that the author asserts outside any supposition. It has a ground if a step with a premise concludes it, a connective gives an example of it, or another unit defines it, sources it or presents it as common knowledge. Only the `sceptic` rejects a claim with no ground, so `READ-CLAIM-BARE` appears for that profile alone. The thesis is the map's thesis, or whatever the gist's thesis unit expresses.
- Inferences: give each step the obligation of its connective as `marker`, or `"marker": null`. A step draws its conclusion at the conclusion unit of its marker's answer, or else at the last unit that expresses the conclusion. A premise is late if its first unit starts after that sentence.
- Suppositions: put the id of the `suppose` unit in the `ctx` of every unit and step that holds under it. The step that draws a conclusion *from* the supposition has an outer context: for `Suppose A. Then B. So if A, then B.`, the step from `B` to `if A, then B` is in `root`. Without such a step the supposition is open. A unit outside that asserts `B` leaks it.
- Objections: a step whose conclusion is expressed by a unit of another holder is an opponent's position; give it as a step, with no premises if the text gives none. Its attack on a step of the author is an objection. The author replies with a step that attacks it, or with a `concede` unit that expresses its conclusion. The author denies a proposition with a `deny` unit, or with `"endorse": "no"` on a reported view; asserting the same proposition elsewhere is then a clash.
- Support: `ARG-THIN` and `ARG-BARE` read the author's defeasible steps that have a premise. A premise is an example if it fills the slot `case` of an `example` step. The text only promises a premise if no step argues for it and every unit that expresses it has the force `promise`. A premise with no argument is the author's word if only the author holds it, always without ground, or if no unit expresses it. `ARG-BARE` is reported once, at the last step of an argument.

### Labels

The result gives each step a label, in the line `Steps` and the field `steps`. A step is `in` if every step that attacks it is `out` and each of its argued premises has an argument that is `in`. It is `out` if an attacker is `in`, or if every argument for one of its premises is `out`. Otherwise it is `undecided`: two steps that attack each other, for instance, or the steps of a circle. So an unanswered objection takes out the step it attacks and everything that depends on it, and an attack by the author on the objection brings them back.

There are two labellings. The first uses the attacks of the map: what the text itself provides. The second adds an attacker for every critical question the reader raises, so the questioned step is `out`.

```
Steps: 3. Under the attacks of the map: s1 out; each other step is in. With the critical questions that the reader raises: o1 out; each other step is in.
```

Here an opponent's step `o1` attacks `s1` and the text does not reply. The reader raises a critical question about `o1`, so with the questions `o1` is out and `s1` is in. Labels are not findings.

The labelling uses the verdicts of tier T4 whenever the reading has forms, even in a T3-only call. A step that the text presents as necessary (`"mode": "deductive"`) is *strict* once it is proved valid: only an attack on a premise can then touch it. A step proved invalid is `out` from the start (`A step that is not valid is out: s1.`). A deductive step with no verdict is treated as defeasible, and if an attack rebuts or undercuts it, `ARG-STRICT-UNPROVED` says so: give the forms and run tier T4.

### The thesis

`ARG-THESIS-OUT` says that the text does not establish its thesis for the profile. A proposition with no argument is established if the profile accepts one of its grounds. A proposition with an argument is established only if a step for it is `in` and every premise of that step is established: a claim whose argument fails is not established merely by being asserted. What the text has inside a supposition holds for the steps that use it, but a supposition is never a ground for the thesis itself.

- It is an error if the thesis is out even when every undecided step is counted as `in`.
- It is a warning if the map's attacks do not decide the matter, or if the thesis stands under the map's attacks but falls to the reader's critical questions.
- The message traces the thesis down to the first fault: `The thesis C2 "One thing was before each other thing." is not established: it rests on C1 "One thing caused each event.", and the only step that concludes C1, s1, is out.`

### Background

`READ-BACKGROUND` lists the background terms of the profile that the text relies on: terms it uses without defining them in time. A reader who lacks one would get a finding at its first use. Read the list to see what the text asks of its reader. If the text's readers do know a term, the owner adds it to the profile's background.

`report` includes the T3 findings for every reading of the version, and `doc_status` counts them; both take the same `profile`. A finding has the same id in every tool, and a decision about it survives a change of profile.

## Validity checks

`check` with `T4` in `tiers` gives a verdict to every step that the text presents as necessary: every step of the map with the mode `deductive`. Give the forms first (see "Forms").

| Verdict | Meaning | Comes with |
|---|---|---|
| `valid` | the premises entail the conclusion | a certificate: the truth table (`table`), a proof that Lean checked (`script`), or inconsistent premises (`trivial`) |
| `invalid` | some situation makes every premise true and the conclusion false | a countermodel (`model`) with at most four things |
| `unknown` | neither was shown | a stage: a proposition has no form (`unformalised`); the step has a modal operator together with a term, an equality or a quantifier (`unsupported`); the proof has not been run (`pending`); or the search found no countermodel and the proof attempt failed (`budget`) |

For each step the server first checks that the premises are consistent, then tries the truth table (treating every non-propositional part as a letter), then searches for a small countermodel, and finally asks Lean for a proof.

| Check | Severity | The finding | Its words |
|---|---|---|---|
| `LOG-INCONSISTENT` | error | the premises of a step are inconsistent. The step is valid for a trivial reason and gives its conclusion no support | the marker of the step |
| `LOG-IDLE` | note | the conclusion of a valid step does not need one of its premises: the others already entail it | the marker of the step |
| `LOG-CIRCULAR` | note | the conclusion of a valid step is one of its premises, or has the same form as one; or valid steps form a circle, each resting on a conclusion of another | the last unit that expresses the conclusion (of the first step, for a circle) |
| `LOG-GAP` | error | a step is invalid. The message describes the countermodel in words: its things and every atomic fact | the marker of the step |
| `LOG-ALT` | warn | a live alternative form of a proposition changes the verdict of a step, in either direction | the first unit that expresses the proposition |
| `LOG-EQUIVOC` | warn | an invalid step becomes valid if two symbols that the reading gives to one word are identified: the step works only if the word means the same thing in both places | the later of the word's two places |
| `LOG-DRIFT` | warn | two units are supposed to say the same thing, but by their forms the second says more, less, or something else | the second unit |
| `LOG-ROUNDTRIP` | warn | a reviewer who did not write a form says that it says more than its words, less, or something else | the first unit that expresses the proposition |
| `LOG-UNKNOWN` | note | a step that the text presents as necessary has no verdict. The message and the `stage` in the evidence say why | the marker of the step |

A finding is at the connective that signals its step, or, for a step with no marker, at the last unit that expresses its conclusion. An unanswered obligation blocks the tier for its paragraph, as at T3, though every step still gets its verdict.

```
Checks of tier T4 on the reading of b1, for the profile sceptic.
The reading has units or answers for each paragraph.
Steps: 2. Under the attacks of the map: s1 out, s2 out. With the critical questions that the reader raises: the same labels. A step that is not valid is out: s1.
Verdicts: s1 invalid (countermodel with 2 things; valid with the alternative 1 of P1), s2 valid (proof that Lean checked).
Commitments of the author: 4 with a form; consistent (model with 1 thing).
Forms in words: 4.
- P1, p01 [0, 5) "Every event has a cause": for each thing x: if x is an event, then (for some thing y: y caused x).
- C1, p01 [7, 14) "there is something that caused every event": for some thing x: for each thing y: if y is an event, then x caused y.
- P2, p01 [15, 26) "If something caused every event, it existed before anything else": for each thing x: if (for each thing y: if y is an event, then x caused y), then (for each thing y: if y is not x, then x existed before y).
- C2, p01 [28, 33) "something existed before anything else": for some thing x: for each thing y: if y is not x, then x existed before y.
Checks: LOG-INCONSISTENT, LOG-IDLE, LOG-CIRCULAR, LOG-GAP, LOG-ALT, LOG-EQUIVOC, LOG-DRIFT, LOG-ROUNDTRIP, LOG-UNKNOWN.
Found: 3 findings.
F-0001 LOG-ALT warn p01 [0, 5) "Every event has a cause": The step s1 is valid if P1 "Each event has some cause." is read as its alternative 1: "for some thing x: for each thing y: if y is an event, then x caused y". The reader gave this alternative as live. Readers: b1.
F-0002 LOG-GAP error p01 [6, 7) "So": The conclusion C1 "One thing caused each event." of the step s1 does not follow from its premise P1 "Each event has some cause.": in one situation, the premise is true and the conclusion is false. The situation has 2 things: a and b. a caused a. b caused b. a is an event. b is an event. Each other atomic statement is false. Readers: b1.
F-0003 LOG-CIRCULAR note p01 [7, 14) "there is something that caused every event": On the reading that makes the step s1 valid (the alternative 1 of P1), the conclusion C1 says what its premise P1 says: the two have one form. The step is then valid, and it gives no new support to its conclusion. Readers: b1.
Repairs:
- LOG-CIRCULAR: Give a reason for the conclusion that does not rest on the conclusion. If the sentence only says a premise again, do not present it as a conclusion.
- LOG-GAP: State the premise that the step needs, and give a reason for it. Remove the sign of the inference, and give another reason for the conclusion. If a form does not say what its sentence says, correct the form with reading_put.
- LOG-ALT: Say in the text which of the two things the sentence means. If the sentence cannot have the other form, give the alternative the status remote with reading_put.
```

Besides the findings, the result has:

- `Forms in words` (field `renderings`): every form rendered in controlled English from the signature's templates, next to the words of the units that express it. The rendering comes from the form, not from the gloss, so a gloss cannot hide what a form says. Read each line: if a form says more or less than its words, correct it.
- `Commitments of the author` (field `commitments`): the propositions with a form that the author asserts or denies outside any supposition, and whether they are jointly consistent. If they are not, tier T3 reports `READ-COMMIT-CLASH`.
- `Restatements` (field `restated`): each pair of units that should say the same thing, with the relation between their forms: `same`, `stronger`, `weaker`, `unrelated` or `unknown`. A pair is two units that the reading joins with the relation `restatement`, or two places where another reader's units express one proposition.
- `steps`: for each step, its verdict, the consistency of its premises, the premises its conclusion does not need (`idle`), its verdict under each live alternative (`alternatives`), its verdict with two symbols of one word identified (`identified`), the frame conditions a modal verdict assumes (`frames`), and the liberties of its forms.

### Proofs

Some steps need a proof from Lean. The server runs each proof with a limit of 20 seconds and keeps the result, so a later check does not run it again. `budget` sets another limit, up to 600 seconds: raise it if a message says that a proof ran out of time. `steps` restricts the proofs to the steps you name (`steps: ["s2"]`); the others stay `unknown` with the stage `pending`, and the verdicts and findings are otherwise unaffected. A stage of `pending` after a full run means that the server has no Lean to call.

`report` and `doc_status` include the T4 findings but never run a proof. If a step is waiting for one, the report says `Tier T4 waits for the run of a proof file`: call `check` with `T4`, then `report` again.

### What to do about a finding

- `LOG-GAP`: read the situation in the message, which makes every premise true and the conclusion false. Do the sentences really allow it? If so, the text needs a premise it does not state, or the conclusion does not follow. If not, a form says less than its sentence: correct the form. The message also says what each bridge premise of the reading does: `Bridge premise 1 ("...") closes the gap: with it, the step is valid.` Such a premise is what the text needs to say.
- `LOG-ALT`: a sentence has two readings and the step is valid on only one. The author should make the text say which is meant. If the sentence cannot really bear the other reading, mark the alternative `remote`.
- `LOG-EQUIVOC`: if the word means two things, the author should use two words, or state the premise that connects them. If it means one thing, give both places the same symbol. The check finds the word through the `lex` entries; with a syntax annotation, `cause` and `caused` count as one word.
- `LOG-DRIFT`: read the two sentences, and use the wording of one in the other. If they do say the same thing, give their units one proposition, or correct a form.
- `LOG-INCONSISTENT`: read the premises. If the text says what the forms say, the text is at fault; if not, correct a form.
- `LOG-CIRCULAR`: the text offers its conclusion as a reason for itself. Check that the forms say what the two sentences say.
- `LOG-IDLE`: see whether the text needs the premise for some other purpose, or whether a form says less than its sentence.
- `LOG-UNKNOWN`: for `unformalised`, give the missing forms. For `budget`, state the intermediate steps, or raise the budget.

### Reviewing forms

A reader who did not write the forms is best placed to see where a form and its sentence part ways. That reader is a reviewer: a new agent, following the protocol `review-forms`. Give the reviewer the handle, the name of the reader who wrote the forms, a name for itself, and the lines `Forms in words`, and nothing else from the reading.

For each form the reviewer answers one question: does the form say what the words say? The answers go in the `reviews` section of the reviewer's own reading:

```json
{"b1": {"P1": {"say": "<the form in words, exactly as given>", "answer": "more", "note": "<why>"}}}
```

The answer is `same`, `more` (the form says more than the words), `less` or `different`. The reviewer's record has its own name (such as `r1`), the role `formaliser`, `readings` in `saw`, and the independence `shared`. Call `check` again on the reading with the forms: every answer other than `same` is a `LOG-ROUNDTRIP` finding. If a form changes afterwards, its review no longer applies; the line `Reviews of another form` names it, and the new form needs a new review.

### Modal steps

A step whose forms use `box` or `dia` is evaluated over Kripke models: a situation has possible worlds, each letter is true or false at each world, and each modality has a relation that says which worlds are possible from which. `box A` says that `A` holds at every possible world; `dia A` that it holds at one or more. The frame condition of a modality is an assumption of every verdict that involves it:

| Condition | What it assumes |
|---|---|
| `K` | nothing |
| `T` | what is necessary is so |
| `S4` | `T`, and what is necessary is necessarily necessary |
| `S5` | `S4`, and what is possible is necessarily possible |
| `KD45` | what is necessary is possible, what is necessary is necessarily necessary, and what is possible is necessarily possible. What is necessary may still be false |

A verdict names the conditions it used (`s1 valid (proof that Lean checked; know as S5)`, and the field `frames`), and so do the messages of `LOG-GAP` and `LOG-INCONSISTENT`. Under another condition the verdict may differ, so choose the one that fits the sense of the words. A modal countermodel has at most four worlds, and the message names them (`w1`, `w2`, …), the world of the step, the letters true at each, and what is possible from each.

Modal steps are supported for letters only (predicates with no arguments). A step that combines a modal operator with a term, an equality or a quantifier is `unknown`, with the stage `unsupported`. The same holds for the author's commitments and for restatements.

## Certificate

A certificate is a Lean file that states the result of every check on a version, for one reader's reading, as a theorem. Lean's kernel checks it. The results then rest on the definitions of the checks, the kernel and three axioms (`propext`, `Classical.choice`, `Quot.sound`), and no longer on the compiled checker.

A theorem states a result as it is. The certificate of a text with an open obligation says that the obligation is open, and an invalid step gets the theorem `step_<id>_invalid`. **A certificate does not mean that the text is free of faults**: read what each theorem states. Nor does it say that the reading is right, or the lexicon complete. It is about the text as this reader read it.

1. If the reading has forms, call `check` with `T4` first. A step that needs a proof gets its verdict there, and a step with no verdict gets no theorem.
2. Call `certify` with the handle and the reader's name. The result has a job handle, such as `essay-3f9a@v001#1a2b3c4d`, each theorem with what it states, and the reason for each step that has none.
3. Call `job` with the job handle. While the state is `running`, ask again later: Lean takes about 10 seconds for one paragraph, 40 seconds for 400 words and 3 minutes for 2,000 words.

| State of a job | Meaning | What to do |
|---|---|---|
| `running` | Lean is checking the file | call `job` again later |
| `certified` | Lean accepted the file, every theorem uses the three permitted axioms only, and the kernel replay did not fail | read the theorems |
| `failed` | Lean rejected the file, a theorem is unproved, or the replay failed. The text gives the state of each theorem and the start of Lean's output | if a reading, an annotation or the lexicon changed since `certify`, call `certify` again |
| `stopped` | the run hit its limit of 10 minutes | certify a longer document in parts, or try again when the server is idle |
| `lost` | the server stopped before the run ended | call `certify` again |

| Theorem | What it states |
|---|---|
| `cover_ok` | the blocks, tokens and words account for every byte of the source, once |
| `syntax_wf` | each annotation in force is a well-formed annotation of its paragraph's words |
| `doc_is` | the paragraphs: the words, sentences and quoted words of each block |
| `obligations_are` | the obligations the document raises |
| `reading_wf`, `reading_scope` | the reading is well formed; the paragraphs it reads |
| `open_obligations` | the unanswered obligations in those paragraphs |
| `style_idle` | the style rules that did not run: those that are off, and those that lack a layer |
| `audit_clarity` | the lexicon audit for the `clarity` pack. `style_clarity` exists only if every paragraph has an annotation in force and the audit lists are empty |
| `style_<pack>` | the rules of the pack that have a finding, as this reader reads the document |
| `step_<id>_forms`, `step_<id>_valid`, `step_<id>_invalid` | the forms of a deductive step, and its verdict. Each live alternative form has theorems `alt_<id>_<n>_…`; a modal step also has `step_<id>_frames` |
| `commitments_forms`, `commitments_clash` | only if the author's commitments are inconsistent: their forms, and the inconsistency |
| `labels`, `labels_questions` | the label of each step: under the map's attacks, and with the reader's critical questions |
| `trace_<profile>` | the coherence findings for each profile: the check, severity and place of each |

After Lean accepts the file, the server replays it through the toolchain's kernel checker: a second, independent check of every declaration. This adds about a minute, during which the job is still `running`.

The server keeps the file in `cert/Cert.lean` of the version, and the result in `cert/certificate.json`: the state, the versions of baroco and Lean, hashes of the source, reading and lexicon, each theorem with its state and axioms, the time taken, and the replay's result. A version has one certificate; calling `certify` again replaces it and stops a job that is still running. The server runs one Lean job at a time, so a `check` that needs a proof waits while a certificate is being checked.

## Reader state

`reader_state` shows what a reader holds after one unit of a reading, taking the text the way the reading says. Use it to see why a place in the text is hard: what is still open there, and what each claim rests on. Give the handle, the reader's name, a profile and a unit id. The last unit gives the state at the end of the text.

| List | Content |
|---|---|
| Defined terms | the technical terms defined so far. A term is defined from the unit that the reading names in its answer to the `TERM` |
| Chains | the chains introduced so far: a chain enters at the first unit that contains one of its mentions |
| Commitments | who takes which proposition to be so, or not so, and on what ground. A unit commits only through the propositions in its `props` |
| Open suppositions | the `suppose` units whose context has not ended, innermost first |
| Open questions | the real questions not yet answered |
| Open promises | the promises not yet kept. A promise kept elsewhere is not open |
| Objections with no reply | the attacks by an opponent's step on a step of the author that the author has neither attacked nor conceded |

A unit commits its holder to each proposition it expresses. With the force `deny`, it commits the holder to the denial instead (shown with `not` before the proposition). A reported view commits whoever holds it. It also commits the author if the author endorses the view, and commits the author to the denial if the author rejects it. Units with the force `question`, `direct`, `promise`, `recall`, `meta` or `aside` commit nobody.

The ground of a commitment is the first of these that applies:

| Ground | When |
|---|---|
| `supposed` | the unit has the force `suppose`, or lies in the context of a supposition |
| `defined` | the unit has the force `define` or `stipulate` |
| `argued` | a step of the map with a premise concludes the proposition. The text names the first such step |
| `background` | the unit's holder is `common` |
| `exemplified` | a connective relates a unit by `instance` to a unit that expresses the proposition |
| `bare` | none of these: the holder's word |

The author's commitment from an endorsed report has the ground `sourced` instead (or `supposed`, under a supposition), and a denial is always `bare` or `supposed`.

A profile accepts some grounds as support. `specialist` and `layperson` accept every ground except `supposed`. `sceptic` accepts only `background`, `defined`, `argued` and `sourced`: it does not take a claim on the author's word. A commitment is marked `not accepted` if the profile does not accept its ground.

The result also says what the unit added to the state and what it removed: the suppositions that ended before it, the questions it answers, the promises it keeps and the objections it replies to.

```
State after the unit u11 of the reading of b1: p02 [36, 43) "So the mind is not a machine" (assert, author).
Profile: sceptic (accepts: background, defined, argued, sourced).
Added by the unit: 1.
- commitment u11 author: N "The mind is not a machine." (argued by s4)
Removed by the unit: 3.
- question O:p02:QUEST:0 p02 [0, 6) "Is the mind a machine?"
- promise O:p02:PROM:13 p02 [13, 16) "I will argue": an argument that the critics are wrong
- objection to N "The mind is not a machine." from u7
Defined terms: 1.
- machine
Chains: 2.
- m1 "the mind"
- k1 "the critics"
Commitments: 10.
- u1 author: R "Each machine follows rules." (exemplified, not accepted)
...
```

Each list in the text shows at most its last 30 items; the structured content has them all. The tool reads the part of the reading that is current for the text and changes nothing in the workspace. A malformed reading has no state: call `report` for its findings.

## Rules for every tool

- A tool result has text for a reader and structured content with the same data.
- When the input is not valid, the result is an error whose text says how to correct it.
- The server keeps its files in the workspace: `.baroco/` under the directory where it starts, or the directory named by the environment variable `BAROCO_HOME`.
