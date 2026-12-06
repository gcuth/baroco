# Usage of baroco

baroco checks a draft of argumentative prose. A language model annotates the text. The server derives the questions, validates each submission, and reports findings that point at exact words. The server calls no model and makes no network connection.

## State of this build

This build has six tiers of checks, T0 to T5. Tier T0 needs no annotation: the server cuts a draft into paragraphs and words, and it runs the style rules that read the words and the Markdown structure. Tier T1 needs a syntax annotation of a paragraph, which `syntax_put` validates and stores. With an annotation, the style rules that read sentences read the sentences of the annotation, some rules read its tree and give a narrower or a more complete result (`STY-W04`, `STY-W06`, `STY-S05`, `STY-T06`), and the rules that need the tree run: `STY-W09`, `STY-S07`, `STY-S09`, `STY-P02`, `STY-T07` and `STY-T08` of the pack `tropes`, and eight rules of the pack `clarity` (`STY-S10`, `STY-S11`, `STY-S13` to `STY-S18`). The rule `STY-S12` of that pack needs a reading too. Each result of `style_check` lists the rules and says what each of them did. Tier T2 needs the reading of a reader, and it shows what the text says to a reader who does not know what the author wants to say. `obligations` gives the questions that a reader of the text answers, `blind_packet` gives a blind reader what it may see of the document, `reading_put` takes the reading of a reader: chains, units, answers and a gist, `intent_put` takes the intent sheet of the author, and `diff` compares two readings, or the intent sheet and a reading. `report` and `doc_status` give the findings of each reading and of each comparison (tier T2). The style rules `STY-S01`, `STY-S03`, `STY-S08` and `STY-T05` read the answers of each reader, the rules `STY-P04` to `STY-P06` read what joins the sentences of a paragraph for each reader, and the rules `STY-C03` to `STY-C06` read what the units of each reader do. Tier T3 checks the coherence of the text for a reader with a profile: `check` runs it on the reading of one reader, and this build has its checks of the technical terms, of the references, of the promises, of the back references, of the questions, of the claims, of the inferences, of the suppositions and of the dialectic, the background probe, the checks of the schemes of the steps and of their support, and the check of the thesis. `check` gives the labels of the steps of the argument map too: which steps stand under the attacks of the map. `reader_state` gives the state of a reader after a unit of a reading. `report` and `doc_status` have the findings of tier T3 for a profile, for each reading. Tier T4 checks the validity of the steps that the text presents as necessary: `check` with the tier `T4` gives each such step a verdict from the forms of its propositions (the section "Validity checks"). `report` and `doc_status` have the findings of tier T4 too. Tier T5 is the certificate of a document: `certify` writes a Lean file that states the result of each check as a theorem, the server runs Lean on the file, and `job` gives the result (the section "Certificate").

## Order of calls

1. `doc_open` with the text of the draft, or with the path of its file. The result has the handle of the document, for example `essay-3f9a@v001`.
2. Give the handle to each later call.
3. `words` with the handle and some paragraph ids, to see the numbers of the words. An annotation refers to a word by its number.
4. `style_check` with the handle, to run the style rules again.
5. `finding_set` for each finding, to record what was decided.
6. `report` with the handle, for every finding with its decision.
7. After a change of the draft, `doc_revise` with the handle and the whole revised text. The result has the handle of the next version, for example `essay-3f9a@v002`. Give this handle to each later call.
8. `doc_status` with the handle, at any time, to see what is done and which call is next.

A syntax annotation is the work of a reader, paragraph by paragraph: `words` for the word table of a paragraph, and then `syntax_put` with the annotation of that paragraph. The section "Syntax annotations" says how.

An uptake check shows what the text says to a reader who does not know what the author wants to say. The drafting session first gives the intent sheet with `intent_put`: the thesis, the claims and the referents that it knows to be delicate. The section "Intent sheet" says how.

A coherence check reads the reading of one reader: call `check` with the handle, the name of the reader and the tiers `["T3"]`, after the reader gave an answer to each obligation. The section "Coherence checks" says how.

A blind reading is the work of a new agent that has only the handle of the document. The drafting session starts the agent and tells it to call `guide` with the topic `read-blind`, or `blind_packet` with the handle. The section "Blind reader" says how.

`guide` has a protocol text for each role: what the role does, with which tools, and by which rules. This text describes the tools and the forms. Each heading of this text is the name of a section: `guide` with the topic `usage` and the argument `section` gives one section, for example `Readings`.

| Topic of `guide` | The role |
|---|---|
| `read-blind` | a blind reader of the document |
| `annotate-syntax` | a syntax reader, who gives the annotation of each paragraph |
| `formalise` | the reader of an argument map, who gives the forms of its propositions |
| `review-forms` | a reviewer of the forms: a new agent with the words of the text and the forms in words |
| `triage` | the owner or the drafting session, to decide about each finding |
| `revise` | the drafting session, to make the next version and to get its layers |

## Tools

| Tool | Input | Output |
|---|---|---|
| `guide` | `topic` (optional); `section` (optional, with a topic) | with no topic: the list of topics, each with its sections, and the recommended first call; with a topic: the text of that topic; with a topic and a section: the text of that section only |
| `doc_open` | `text` or `path`; `title` (optional); `packs` (optional) | the handle of the first version of the document; the paragraphs with their ids and word counts; the findings of the style rules that need only the words and the Markdown structure |
| `doc_revise` | `doc` (the last version); `text` or `path`; `packs` (optional) | the handle of the next version; for each paragraph its id, its word count and its status (`unchanged`, `changed`, `new`); the removed paragraphs; the stale syntax annotations; the stale paragraphs of the readings and of the intent sheet; the findings |
| `doc_status` | `doc`; `profile` (optional: `specialist`, `layperson` or `sceptic`) | the state of the layers of each paragraph: the record of the words, the syntax annotation of each reader and the reading of each reader; the number of open obligations of each reading; the state of the intent sheet; the number of findings and of open findings of each tier, T0 to T4; the tool to call next |
| `words` | `doc` (a handle); `paras` (paragraph ids) | the word tables of those paragraphs: for each word, a line with its number, a tab and the word |
| `style_check` | `doc` (a handle); `packs` (optional); `paras` (optional) | the findings of the style rules; the rules, each with the fact that it ran, with the layer that it needs, or with the layers that it ran without |
| `lexicon` | `op`: `get`, `audit` or `put`; `cls` (optional, with `get`); `doc` (with `audit`); `entries` and `reader` (with `put`) | `get`: the word classes of the lexicon with their members, the registers and the senses of words, or the members of one class. `audit`: the words of a document that are not common and have no register; with syntax annotations, also the verbs and the nouns that need a decision on a class. `put`: the record of the decisions |
| `finding_set` | `doc`; `finding` (an id); `status`; `reason` (necessary for a waiver); `blame` (optional) | the record of the decision |
| `report` | `doc`; `format` (`markdown`, `json` or `argdown`); `min_severity` (optional); `profile` (optional: `specialist`, `layperson` or `sceptic`) | the report: every current finding of the tiers T0 to T4 in text order, what tier T4 knows of each reading with forms, the checks that ran and that did not run, the syntax annotations and their states, the number of obligations and of places where a narrow form raised none, the numbers of each reading and the record of each reader, the agreement of each comparison, the state of the intent sheet, the waivers, the lexicon overrides, the words with a register and who decided each one, and the words that the lexicon audit asks about |
| `syntax_parse` | `doc` (the last version); `para` (a paragraph id); `reader` (optional: the name of the parser as a reader, `parser` without it) | the result of `syntax_put` for the rows that the parser of the server gives to the paragraph |
| `syntax_put` | `doc` (the last version); `para` (a paragraph id); `reader` (a name); `conllu` (the annotation as CoNLL-U text) | the fact that the annotation is accepted or rejected; the number of its sentences and rows; the findings of the validation; the obligations that an accepted annotation adds |
| `reading_put` | `doc` (the last version); `reader` (the record of the reader); `chains`, `units`, `answers`, `map`, `forms`, `gist`, `reviews`, `remove` (each optional) | the fact that the reading is accepted or rejected; the findings; the numbers of the obligations, and the first obligations that are still open |
| `blind_packet` | `doc` (the last version); `paras` (optional); `level` (`words` or `syntax`); `reader` (optional) | the packet of a blind reader, as text: the record of the reader, the protocol, the text of the paragraphs, and the word table and the obligations of each paragraph that the reader reads; the later paragraphs and the call for the next packet |
| `source_put` | `key` (the citation key of a source, such as `smith2020`); `text` or `path` | the number of the words of the registered text of the source |
| `intent_put` | `doc` (the last version); `thesis`, `claims`, `referents`, `opponents`, `terms` (each optional) | the fact that the intent sheet is accepted or rejected; the findings; the numbers of the parts of the sheet |
| `diff` | `doc` (a handle); `a` and `b` (the name of a reader, or `intent`); `kinds` (optional) | the comparison of two readings, or of the intent sheet and a reading: the agreement for each kind of item, and a finding for each contested item |
| `obligations` | `doc` (a handle); `paras` (optional); `kinds` (optional) | the obligations: each question that a reader of the text answers, with its id, its words and the form of its answer; the number of places where a narrow form raised no obligation |
| `check` | `doc` (a handle); `reader` (the name of a reader with a reading); `tiers` (`["T3"]`, `["T4"]` or the two); `profile` (optional: `specialist`, `layperson` or `sceptic`); `steps` (optional, for tier T4: the ids of the steps whose proofs the server runs); `budget` (optional, for tier T4: the number of seconds for the proof of one step) | the findings of the checks of the tiers on the reading, for the profile; the paragraphs that an open obligation blocks; the labels of the steps of the argument map; with tier T4, the verdict of each step that the text presents as necessary |
| `reader_state` | `doc` (a handle); `reader` (the name of a reader with a reading); `profile` (`specialist`, `layperson` or `sceptic`); `at` (the id of a unit) | the state of a reader after the unit: the defined terms, the chains, the commitments with their grounds, the open suppositions, the open questions, the open promises and the objections with no reply; what the unit added to the state, and what it removed from it |
| `certify` | `doc` (a handle); `reader` (the name of a reader with a reading) | the handle of a job, and each theorem of the certificate file with the result that it states. The server writes the certificate file of the version and starts Lean on it |
| `job` | `job` (the handle of a job, as `certify` gave it) | the state of the job: `running`, `certified`, `failed`, `stopped` or `lost`. When the run of Lean ended, the certificate of the document |

## Findings

A finding names its check, for example `STY-W02`, and has a severity: `error`, `warn` or `note`. It points at a span of words in one paragraph: `p01 [3, 4)` is word 3 of paragraph `p01`, and `[3, 6)` is the words 3, 4 and 5. The server cuts the quoted words of a finding from the source. The quoted words have the markup between the words, and no HTML comment.

A line of a result is one finding: its id, its check, its severity, its place, the quoted words, and the message. A finding that rests on the annotation or on the reading of a reader names the reader, and a finding with a flag names the flag. For example:

```
F-0001 STY-W02 error p01 [1, 2) "delve": Stock vocabulary (class stock).
F-0007 STY-S03 error p02 [21, 25) "Is that so?": Question answered at once (a rhetorical question). Readers: b1. Flags: corroborated.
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

With syntax annotations, the audit reads lemmas: a register for `supervene` is a register for `supervenes` too. It then has two more lists. The first has the verbs with no decision on the class `animate`, which holds the verbs that only a person does, such as `argue` and `believe`. The second has the nouns that look like nominalisations, such as `payment`, with no decision on the class `nominal`, which holds the nouns that name an action. A word has a decision if it is in a class of the lexicon or has a register: the register `plain` says that a word is in no such class. The rules that ask who does an action read these classes, so they cannot flag a word with no decision.

The report has the section "Lexicon audit" with the two lists, and it says whether the pack `clarity` is certified for the document: each paragraph has a syntax annotation in force, and the two lists are empty. Until then, a rule of the pack can miss a fault, because it cannot flag a word with no decision.

`lexicon` with the operation `put` records a decision with the name of its reader. The field `register` of `entries` gives registers, and the field `cls` adds members to classes: `{"register": {"rise": "plain"}, "cls": {"animate": ["argue"], "nominal": ["payment"]}}`. Add a word to a class only if the reader of the text decided it: a wrong member gives wrong findings in each later document of the workspace.

`lexicon` with the operation `put` records such decisions: `entries` is `{"register": {"supervenience": "technical"}}`, with each word in lower case, and `reader` is the name of the reader who decided, for example `b1` or `owner`. The decisions are in the local lexicon of the workspace, with the name of the reader, and they hold for each document of the workspace. A later decision about a word replaces the earlier one.

If the text uses a technical term in more than one sense, give the senses of the term in the field `sense` of `entries`: `{"sense": {"cause": ["efficient", "final"]}}`. A term has two senses or more, and the id of a sense has lower-case letters, digits and hyphens. Each use of the term then has a question for its sense.

Some rules run on the words, and a syntax annotation or a reading refines them. Without that layer, the text of a result has a line such as `Run without the layer syntax: STY-W04, STY-W06, STY-T06.` A line such as `Run without the layer syntax for p03: STY-S02, STY-S04.` names the paragraphs that have no annotation, when other paragraphs have one. A finding of such a rule is an approximation. For example, `STY-W04` finds a form of `do` before `work`, and it cannot see that `work` is a verb in a question. Read the quoted words before you blame the text. In a paragraph with a syntax annotation, `STY-W04` gives a finding only if `work` is below the form of `do` in the tree and the subject of the clause is no person: `we do the hard work` is no finding. A rule that needs the layer, such as `STY-W09`, does not run with no annotation: a result says so in a line such as `Not run, because the layer syntax is absent: STY-W09.`

Five rules read the answers of the readings of a version. `STY-S03` finds a question that a reader takes as rhetorical: the answer of the reader to its obligation `QUEST` is `rhetorical`. `STY-T05` makes a word such as `clearly` a ban, where the answer of a reader to its obligation `STANCE` names no unit that supports the claim. `STY-S01` finds a denial with a correction, such as `It is not a bug, but a feature.`: the place of an obligation `NEGC` that a reader answers. The finding is an error if the answer names no unit that puts the denied claim forward (`{"claim": null}`), because the text then argues against nobody, and a warning if it names one. `STY-S08` finds a range without a scale, such as `from startups to banks`: the place of an obligation `RANGE` whose answer is `{"scale": null}`, because the reader finds no scale that joins the two ends. `STY-Q01` finds a quotation with no source: the place of an obligation `QUOTE` whose answer is `{"source": null}`, because the reader finds no name of the speaker of the quoted words in the text. Name the source, with a citation. These three rules need a reading: without one, a result names them in a line such as `Not run, because the layer reading is absent: STY-S01, STY-S08, STY-Q01.`

Three rules of the pack `clarity` need a reading too. They read what joins the sentences of a paragraph for a reader. Two sentences have a link if a chain has a mention in each of them, or if an answer of the reader has an end in each of them: the ends of an answer are the first word of its obligation, the words of each unit that it names, and the words that it names. So a connective joins the sentences of its sides, a pronoun joins its sentence to the sentences of its chain, and a question joins its sentence to the sentence of the unit that answers it. `STY-P05` finds two sentences in a row of one paragraph with no link: the finding is at the second sentence. `STY-P06` finds a connective that a reader takes as a contrast (`"type": "contrast"`) between two sentences with no other link, such as `Kant liked walks. However, the weather was bad.` `STY-P04` finds the last sentence of a paragraph of three sentences or more that adds nothing: a unit before the sentence expresses each proposition of the units of the sentence, and no chain has its first mention in the sentence.

Each of the three rules says that a reading does not have something. So they read a sentence only if the reading has an answer to each obligation at its words, and only if the sentence has no place where a narrow form raised no obligation. `STY-P05` and `STY-P06` read only a reading with a chain, and `STY-P04` reads only a last sentence whose units express a proposition. For these rules, a reader gives each chain with each of its mentions, answers each obligation, and gives each unit its propositions in `props`.

Two rules of the pack `estimative` read the forces of the units. `STY-E01` finds a vague likelihood word, such as `might`, and `STY-E04` finds a certainty word, such as `definitely`. For a reader, such a word is a finding only in a unit that the author asserts: a unit with the force `assert` and the holder `author`. So give a unit of its own, with the force `report`, to the words of a view that the text reports inside a sentence: the unit of a word is the shortest unit that has it.

Four rules of the pack `tropes` need a reading and read what its units do. `STY-C03` finds a point that the text says again and again: more than 3 units with the force `assert` express one proposition, and the units of the first paragraph and of the last paragraph do not count. `STY-C04` finds signposts: each unit with the force `meta` counts for a budget of 1 for each 250 words, and a paragraph with a unit of the force `promise` and a unit of the force `recall` is a finding. `STY-C05` finds a point that the text grants and then leaves, such as `Granted, trains are slow. But trains are safe.`: a unit with the force `concede`, then an assertion, and no step of the map that replies. A step replies if the point is one of its premises, if it attacks a step that has the point as a premise or as its conclusion, or if the assertion is a premise or the conclusion of the step. `STY-C06` finds 3 analogies or more in a row: units with the force `exemplify` that each express a premise of a step with the scheme `analogy`. For these rules, a reader gives each unit its force and its propositions, and gives the steps of the map with their schemes.

Two rules read the kinds of the chains of a reading, in a paragraph with a syntax annotation. `STY-S12` finds a thing that does what only a person does, such as `The method assumes that the list is complete.`: the subject of a verb of the class `animate` is of a chain of the kind `object`, `abstract` or `place`. `STY-P02` finds a short sentence with an abstract subject, such as `Trust is fragile.`: the subject is of a chain of the kind `abstract`. So give each chain the kind of the thing that it is about, give each mention of the chain, and answer the obligation `REF` of a pronoun with the chain: a subject with no chain gives no finding.

`STY-T08` finds a label that the text coins, such as `the complexity trap`, in a paragraph with a syntax annotation: a noun such as `trap`, `paradox` or `divide` with a word that says what the label is about. The finding is a warning. For a reader, it is an error if the label recurs and no unit of the reader defines it: give the force `define` to the unit that says what a label names. If the label is a term of the field, register its head as `technical` with `lexicon`: the rule then gives no finding. Such a finding names its reader in the field `readers`, and each reader has a finding of its own. A finding of the words stays a finding if one reader at least keeps it. So the warning for `clearly` is no finding while each reader of the version finds no support: the report then has the ban of each reader. If no reading reads a paragraph, a result has a line such as `Run without the layer reading for p03: STY-S01, STY-S03, STY-S08, STY-T05.`

Some rules read sentences, for example `STY-S04` (three sentences in a row with the same first two words). With no syntax annotation, the server cuts a paragraph into sentences at the end marks. A sentence can start with a code span, with mathematics or with a citation key such as `@smith2020`: these have no words, so the first word of such a sentence is the word after them. This cut can be wrong, for example after an abbreviation that the lexicon does not have. The quoted words of a finding show the sentences as the server cut them.

The style rules do not read the words inside a quotation: the words between two double quotation marks, and the words of a block quotation. The rules of the pack `format` read them, because they are about the characters of the document.

Two rules read the markup at the start of a block. `STY-F02` finds a list item that starts with strong emphasis, such as `- **Speed:** the tool is fast.` `STY-F04` finds a paragraph that starts with emphasis or with strong emphasis, such as `**In short.** The tool is fast.` The finding quotes the words of the emphasis.

The rule `STY-Q02` finds a quotation whose words are not in the text of its source: `Smith says "the result is not robust" [@smith2020, p. 4].`, where the text of the source says `the result is robust`. The rule needs the text of the source. Register it with `source_put`: give the citation key of the source, and its text or the path of its file. The documents of the workspace share the registered texts. The source of a quotation is each source that a citation in a sentence of the quotation names, and the rule reads the quotation only if each of these sources has a registered text. The rule compares words: the case of a letter and the punctuation make no difference. Mark each change of the words of a source: an ellipsis (`...` or `…`) for words that you leave out, and square brackets for words that you add, as in `"the [first] result ... is new"`. Without a registered text, a result has the line `Not run, because the layer sources is absent: STY-Q02.`

The rule `STY-Q03` finds a direct quotation whose citation has no page and no section: `Smith says "the result is robust" [@smith2020].` Give the place of the quoted words, as in `[@smith2020, p. 12]` or `@smith2020 [p. 12]`.

The rule `STY-F05` finds each heading. It is off by default, and a result names it in the line `Off: STY-F05.` The owner turns it on in the lexicon, for a text that must have no heading.

The author can waive a rule for one block of text in the source. The waiver is a comment on lines of its own before the block: `<!-- baroco: allow STY-F01 because the dashes are in a quoted title -->`. The rule then gives no finding in this block, and its hits there do not count for a budget. A result names these blocks in a line such as `Waived in the source: STY-F01 in p03.` The report lists each waiver with its reason and with the number of hits that it leaves out. A comment that starts with `baroco:` and waives nothing gives the finding `SRC-WAIVER`: correct the comment.

Some rules have a budget: for example, 2 em dashes for each document, or 1 passive clause with no agent for each 10 clauses. Such a rule gives a finding only for each hit over the budget, and the message says which hit this is.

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

The next version takes the syntax annotations of the paragraphs that it keeps. An annotation is stale if its paragraph has other words now: the result of `doc_revise` names these annotations in a line that starts with `Stale annotations`, and in the field `stale`. A stale annotation takes no part in a check. Send a new annotation of the paragraph with `syntax_put` and the new handle. A change of the markup of a paragraph, for example new emphasis, keeps its words, so its annotation is not stale.

The next version also takes the reading of each reader. A paragraph with other words, and a removed paragraph, is stale for a reading: the reading of the next version does not have the items for it, or an item that names one of them. The result of `doc_revise` names each reader and paragraph in a line that starts with `Stale readings`, and in the field `stale_readings`. The obligations of such a paragraph are open again: send the items for it with `reading_put` and the new handle.

A finding that is in the two versions keeps its id and its decision. A finding is in the two versions when its paragraph, its place in the paragraph and its quoted words are the same. A finding with the decision `fixed` that the text still has is open again: the result says so in a line that starts with `Open again`.

## Words

The server fixes the words of each paragraph. A paragraph has an id: `p01`, `p02`, and so on. A word has a number in its paragraph; the first word has the number 0. A punctuation mark is a word in this sense, but it does not count in a word count. A contraction such as `don't` is two words: `do` and `n't`. A hyphenated compound is one word.

## Syntax annotations

A syntax annotation gives each word of a paragraph its lemma, its part of speech, its features, its head and its relation, as a treebank of Universal Dependencies does. A reader makes it: a model session, a parser or a person. The reader has a name, for example `s1`: lower-case letters, digits and hyphens, with a letter first. The word `intent` is no name of a reader.

For each paragraph:

1. Call `words` for the word table of the paragraph.
2. Write one row for each word, in order, with the form of the word exactly as the table has it. Do not correct a form, and do not cut a word in another way. A contraction is two words in the table, and a word with a hyphen is one word.
3. Call `syntax_put` with the handle of the last version, the paragraph id, the name of the reader and the rows.
4. If the annotation is rejected, correct the rows that the findings name, and send the whole annotation again.

The rows are CoNLL-U text. A row has ten columns with a tab between each two of them, and no spaces in their place: the id of the word in its sentence, the form, the lemma, the part of speech, `_`, the features or `_`, the id of the head, the relation, `_`, and `_`. A blank line ends a sentence, and the ids start again at 1 in each sentence. The head of the root of a sentence is 0. A line that starts with `#` is a comment. A range line such as `2-3` can give the form of a token of two words.

```
1	It	it	PRON	_	_	4	nsubj	_	_
2	does	do	AUX	_	Mood=Ind|Tense=Pres|VerbForm=Fin	4	aux	_	_
3	n't	not	PART	_	_	4	advmod	_	_
4	follow	follow	VERB	_	VerbForm=Inf	0	root	_	_
5	.	.	PUNCT	_	_	4	punct	_	_
```

The parts of speech are the 17 tags of Universal Dependencies, such as `NOUN`, `VERB`, `AUX` and `PUNCT`. The relations are the 37 universal relations, such as `nsubj`, `obj` and `obl`, and the subtypes for English, such as `nsubj:pass`, `aux:pass`, `obl:agent`, `acl:relcl`, `nmod:poss` and `compound:prt`. Give each verb and each auxiliary the feature `VerbForm`, and each finite verb the feature `Tense`. Give each plural noun the feature `Number=Plur`: the server then asks how many things a plural subject with no determiner speaks of.

Where a careful reader could attach a word in a second way, record the second analysis in the last column: `Alt=<head>:<relation>:live`. Write `remote` in the place of `live` for an analysis that is possible but not probable. An alternative gives one other head to one word, and the other words keep their heads: the heads must still make a tree with one root. A style finding that a live alternative removes has the flag `analysis-dependent`, and its message names the word: the text can be read in a way that has no such fault.

An error rejects the annotation, and the server does not store it:

| Check | The rows must be such that |
|---|---|
| `SYN-ECHO` | each row has the form of its word, character for character |
| `SYN-COVER` | the rows cover each word of the paragraph, in order, once |
| `SYN-ROOT` | each sentence has one root: one row with the head 0, and this row only has the relation `root`; an alternative does not change which word is the root |
| `SYN-CYCLE` | each head is a row of the sentence and not the row itself, and no heads make a cycle; the head of an alternative is not a word below its word |
| `SYN-LABEL` | each part of speech and each relation is in the lists |

The findings of a rejected annotation have no id: they are not findings of the document. A text with a fault of the form, such as spaces in the place of tabs, is an error of the tool, and its text names each line with a fault.

An accepted annotation can have warnings and notes. They are findings of the document, with ids, and `finding_set` records a decision about each of them.

| Check | Severity | Meaning |
|---|---|---|
| `SYN-LABEL` | note | a relation has a subtype that is not in the list; the checks read the relation with no subtype |
| `SYN-FEAT` | warn | a verb or an auxiliary has no feature `VerbForm`, or a finite verb has no feature `Tense` |
| `SYN-PUNCT` | warn | a punctuation mark is the head of a word |
| `SYN-ESCAPE` | warn | more than 2 words in 100 of the paragraph have the tag `X` or the relation `dep` |
| `SYN-NONPROJ` | note | a word between a word and its head is not below that head: an arc crosses a different arc |
| `SYN-LONG` | note | a sentence has more than 60 words: its annotation is less reliable |

A statistical parser can be a reader of the syntax layer too. `syntax_parse` runs the parser of the server on one paragraph, and stores its rows as the annotation of the reader `parser`: the result is that of `syntax_put`. The parser is an optional part of the server. If the server has none, the tool says so: the owner sets the environment variable `BAROCO_PARSER` to the command of a parser of Universal Dependencies. The rows of a parser need no model session, so they are a cheap first annotation, and a second opinion on the rows of a syntax reader: `DIFF-ATTACH` shows each word to which the two give two heads.

A paragraph can have the annotations of two readers or more. `style_check`, `report` and `doc_status` then compare the annotation in force with each other annotation of the paragraph. A word to which two readers give two heads has the finding `DIFF-ATTACH`, a note: `The readers parser and s1 give the word "telescope" two heads: "man" (3) and "saw" (1).` Read the sentence in the two ways. If a reader can take it in the two ways, change the sentence so that it has one structure. If one annotation is wrong, send it again with `syntax_put`.

The result for an accepted annotation lists the obligations that the annotation adds: a `UNIT` for the head of each clause, and the question of each narrow form to which the annotation gives a listed part of speech. If another reader, whose name is first in the order of the names, has a correct annotation of the paragraph, that annotation stays in force, and the result says so.

An accepted annotation replaces the earlier annotation of the paragraph by the same reader. `syntax_put` takes the handle of the last version only. A paragraph with no word, such as a paragraph that is one code span, has no annotation.

The style rules read the annotations. For a paragraph with a correct annotation, the sentences are those of the annotation, and a member of a word class matches a word by its lemma too: `delved` matches the member `delve`. A member with a part of speech, such as `leverage/VERB`, matches a word with this lemma and this part of speech. A finding that the rules do not give without the annotation names the reader in the field `readers`: read the row of the word before you blame the text. Each other finding keeps its id and its decision. If two readers gave a paragraph, the rules read the annotation of the reader whose name is first in the order of the names. The text of a result names the annotation in force: `Syntax in force: s1 for p01, p02.`

`doc_status` says what is left to do. Its text has a line for each reader, for example `Layer syntax of the reader s1: stale for p02; absent for p03.` An annotation is `current` if it is a correct annotation of the words of its paragraph, and `stale` if it is not. The state `absent` means that the reader gave an annotation of other paragraphs and not of this one. While a reader has a paragraph with no current annotation, the next call that `doc_status` names is `syntax_put` for the first such paragraph.

## Obligations

An obligation is a question that the server puts to the reader of a text, at some words of a paragraph. The server computes the obligations from the words, the trigger forms of the lexicon and the syntax annotation, so a reader cannot leave a question out. `obligations` lists them: for the whole document, or for the paragraphs and the kinds that the call names.

| Kind | Raised by | Question | Answer |
|---|---|---|---|
| `UNIT` | each sentence with a word; in a paragraph with a syntax annotation in force, also the head of each clause | what does it say, with what force, and who says it? | `units` |
| `REF` | a pronoun or a demonstrative: `it`, `they`, `this`, `the former`; `that` and `one` are narrow | what does it refer to? | `reference` |
| `CONN` | a connective: `so`, `because`, `if`, `however`, `it follows that`; `for`, `as`, `before`, `after` and `until` are narrow | which relation does it signal, and between which units? | `relation` |
| `ATTR` | a reporting verb or a frame: `argues`, `according to`, `on * 's account` | whose view is it, how far does the view extend, and does the author endorse it? | `attribution` |
| `STANCE` | a word of assurance or a hedge: `surely`, `of course`, `perhaps`, `seems` | what in the text supports the marked claim? | `support` |
| `QUEST` | each sentence that ends in a question mark | is it a real question, and where does the text answer it? | `question` |
| `PROM` | a forward reference: `I will argue`, `below` | what does it promise, and where does the text deliver it? | `promise` |
| `BACK` | a back reference: `as noted`, `above`, `recall` | what does it point at? | `pointer` |
| `SCOPE` | a sentence with two scope-bearing words or more: `every`, `no one`, `not`, `must`, `if`, `a` | which takes scope over which? | `order` |
| `MODAL` | a modal word: `must`, `may`, `can`, `have to`, `necessarily` | which kind of modality does it have? | `modality` |
| `QUANT` | a quantifier: `every`, `all`, `no`, `most`, `a few`, `almost all` | how many does it say, and of which things? | `quantity` |
| `NEGC` | a negation with a correction after it: `not ..., but ...`; `not ... — ...`; `not .... Rather, ...` | was the denied claim put forward, and where? | `denial` |
| `TERM` | the first use of a technical term: a word with the register `technical` in the lexicon | in which sense does the text use the term? | `sense` |
| `DEF` | in a paragraph with a syntax annotation, a singular noun phrase with the determiner `the` and no earlier mention of its noun: `the door`, after no word `door` | what makes it definite? | `definiteness` |
| `CMP` | a comparative with no `than` after it in its sentence: `the new tool is better` | what does it compare with? | `standard` |
| `EX` | a form that introduces an example: `for example`, `such as`, `consider` | which general claim does it give an example of? | `instance` |
| `QUOTE` | a quotation: the words between two double quotation marks, or a block quotation | who is quoted? | `source` |
| `CITE` | a sentence with one citation or more: `The result is robust [@smith2020].` | which claim do the citations support? | `claim` |
| `RANGE` | the word `from` with the word `to` after it in one sentence: `from startups to banks` | which scale joins the two ends of the range? | `scale` |

An obligation has the id `O:<paragraph>:<KIND>:<first word>`, for example `O:p01:CONN:6`, its words in the field `span`, and its question as text. A line of the result has the three: `O:p01:CONN:6 [6, 7) Which relation does "So" signal, and between which units?`

- The kinds do not hide each other: `it follows that` raises a `CONN`, and its word `it` raises a `REF`.
- A sentence with two scope-bearing items or more raises a `SCOPE` at its words. An item is a place where a form of the kinds `SCOPE`, `MODAL` or `QUANT` matches the words. The forms of the three kinds match as one list, and the longest match wins: `a few` is one item, and so is `no one`. The forms `a`, `an` and `some` are weak: a sentence whose items are all weak raises nothing. The question names each item with the number of its first word: `Which takes scope over which: "Every" (0), "a" (3)?`
- A negation with a correction form after it raises a `NEGC`. The negations are `not`, `n't`, `never` and `no`. The correction forms are `but`, `rather`, `instead`, a dash and a semicolon. The correction form is in the sentence of the negation, or it is the first word of the next sentence, and no other negation or correction form is between the two. The obligation has the words from the negation to the correction form: `Was the claim that the text denies with "not", before "but", put forward, and where?`
- In a paragraph with a syntax annotation, a singular noun phrase with the determiner `the` raises a `DEF`, if no earlier word of the document mentions its noun: `What makes "The door" definite?` The noun is a common noun without the feature `Number=Plur`, and the determiner is a dependent before it with the relation `det` and the lemma `the`. A word mentions the noun if it has the form of the noun, or the form of its lemma, in a paragraph with an annotation or with none. A plural form is no mention: a reader then says that the thing is familiar. The obligation has the words from the determiner to the noun, and its source is `phrase`. As the kind `TERM` does, this kind depends on the paragraphs before the paragraph of the obligation. A phrase can name no one thing, as in `on the other hand`: a reader says so with a reason for no answer.
- A comparative raises a `CMP` at its words if the text does not say what the comparison is with: `What does "better" compare with?` The comparatives are forms of the lexicon, such as `more`, `less` and `better`. In a paragraph with a syntax annotation, a word with the feature `Degree=Cmp` is a comparative too, such as `faster`: its source is `comparative`. A comparative raises nothing if the next comparative or end form after it is the end form `than` in its sentence. In `better and more simple than the old one`, the word `than` is after `more`, so `better` raises the question, and a reader gives the words of the standard. A comparative can have another sense, as in `more or less`: a reader says so with a reason for no answer.
- A form that introduces an example raises an `EX` at its words: `Which general claim does "for example" give an example of?` The words `for example` are a connective too, so they raise a `CONN` with the same words. The form `consider` has other senses, as in `consider the offer`: a reader says so with a reason for no answer.
- A quotation raises a `QUOTE` at its words: `Who is quoted here?` A quotation is the words between two double quotation marks, or the words of a block quotation. Marks with no word between them raise nothing. The marks can be for a word that the text mentions, and for no words of a speaker: a reader says so with a reason for no answer.
- A sentence with one citation or more raises a `CITE` at its words, and the question names each citation by its first key: `Which claim of the text has the support of the citations @smith2020 and @lee2019?` A citation has no words. Between two words of one sentence, it is of that sentence. Between two sentences, a citation in brackets is of the sentence before it, and a key with no brackets is of the sentence after it, as for the rule `STY-Q03`.
- The word `from` with the word `to` after it in its sentence raises a `RANGE`, if no other `from` or `to` is between the two. The obligation has the words from the one to the other: `Which scale joins the two ends of the range in "from startups to"?` The pattern reads words only, so it has places that give no range, such as `from here it is easy to see`: a reader says so with a reason for no answer.
- A word with the register `technical` in the lexicon is a use of a technical term, and the first use of each term in the document raises a `TERM`. In a paragraph with a syntax annotation, the lemma of a word names its term, so `premises` is a use of the term `premise`. The obligations of this kind depend on the paragraphs before them: a paragraph has no `TERM` for a term that an earlier paragraph uses. The record has the term in the field `term`. A text can use a term in more than one sense. The lexicon then has the senses of the word (`lexicon` with the operation `put`, in the field `sense`): each use of such a term raises a `TERM`, the question names the senses, and the record has their ids in the field `senses`.
- A narrow form, such as `that`, raises an obligation only where a syntax annotation gives its word a listed part of speech. The result counts each other place: `Places where a narrow form raised no obligation: 3 (REF that 1, CONN before 2).` The report has the same line in its section "Obligations".
- In a paragraph with a syntax annotation, a plural noun with no determiner that is the subject of a clause in the present tense raises a `QUANT` at its word: `dogs bark` does not say how many dogs. The noun has the feature `Number=Plur`. A subject with a numeral, with a possessor or with a quantifier such as `few` raises no second question.
- In a paragraph with a syntax annotation, the head of each clause raises a `UNIT` at its word. A unit that has this word answers it. A sentence whose first word is the head of a clause has one `UNIT` at this word.

## Readings

A reading says what a reader takes the text to say. It has chains (the things that the text refers to, with the places of their mentions), units (words of one paragraph that do one thing), an answer to each obligation, an argument map, and a gist. Report what a careful reader takes the words to say. Do not repair the text.

1. Call `obligations` for the questions, and `words` for the numbers of the words.
2. Call `reading_put` with the record of the reader and some sections. Send the units before the answers that name them, or in the same call.
3. Read the result. If the reading is rejected, correct what the findings name, and send the sections again. If it is accepted, the result names the paragraphs that the reading reads: those in which it has a unit or an answer. It lists the obligations of these paragraphs that are still open.
4. Send more sections until no obligation is open in the paragraphs that you read. An item with the id of a stored item takes its place. The argument `remove` removes stored items by id.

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

- The record of the reader: `id` (a name such as `b1`), `role` (`blind`, `author`, `syntax`, `formaliser`, `parser`, `human`), `independence` (`fresh`: a new context that saw only the text, the words and the syntax annotations; `shared`: the drafting session; `tool`) and `saw` (a list of `text`, `words`, `syntax`, `intent`, `readings`, `findings`, `versions`, `files`).
- A place is `{"para": "p01", "span": [16, 17]}`: the words from the first number up to, and without, the second number.
- A chain: `id`, `label`, `kind` (`person`, `group`, `object`, `place`, `event`, `abstract`, `claim`, `text`, `other`) and `mentions` (places). A pronoun whose answer names the chain needs no entry in the mentions.
- A unit: `id`, `para`, `span`, `force` (`assert`, `suppose`, `define`, `stipulate`, `question`, `direct`, `promise`, `recall`, `concede`, `deny`, `report`, `exemplify`, `quote`, `meta`, `aside`), `holder` (`author`, `reader`, `hypothetical`, `common`, or the id of an opponent or the citation key of a source) and `ctx` (`root`, or the id of the supposition that is open). A unit with the force `report` also has `endorse` (`yes`, `no`, `neutral`, `unclear`). Each sentence has a unit. Two units share words only if one of them is inside the other.
- An id is a letter and then letters, digits, hyphens and underscores. The words `root` and `outside` are no ids. A chain and a unit do not share an id.
- The id of an opponent or of a source is the citation key that the text gives, or the last name in lower case, such as `smith`. The comparison of two readings takes two holders as the same holder only if they have the same name.
- The gist: `thesis` (the id of a unit, or `null`), `supports` and `unargued` (lists of ids of units).

An answer has the form of the kind of its obligation:

| Kind | Answer |
|---|---|
| `UNIT` | no answer in `answers`: a unit that has a word of the sentence, or the head of the clause, answers it |
| `REF` | `{"type": "chain", "chain": "e1"}`; `{"type": "bound", "ante": <place>}` for a word that a quantifier phrase binds; `{"type": "discourse", "range": <place>}` for a word that points at a part of the text; `{"type": "expletive"}`; `{"type": "generic"}`. The first three can have `"cataphoric": true` |
| `CONN` | `{"type": "inference", "from": [<unit ids>], "to": <unit id>, "mode": "deductive"}`, with the mode `deductive` or `defeasible`; `{"type": <relation>, "from": [<sides>], "to": <side>}` for each other relation, where a side is a unit id or a place; `{"type": "none"}` |
| `ATTR` | `{"holder": <holder>, "extent": <place>, "endorse": "yes"}`, with `yes`, `no`, `neutral` or `unclear` |
| `STANCE` | `{"support": [<unit ids>]}`; an empty list says that nothing in the text supports the claim |
| `QUEST` | `{"type": "open", "answer": <unit id or null>}`; `{"type": "rhetorical", "asserts": <unit id>}` |
| `PROM` | `{"gloss": "...", "delivered": <unit id, "outside" or null>}` |
| `BACK` | `{"target": <unit id, place or null>}` |
| `SCOPE` | `{"order": [0, 3]}`: two items or more of the obligation, each by the number of its first word, from the item with the widest scope to the item with the narrowest. An item that the order does not name takes no part in it |
| `MODAL` | `{"modality": "deontic"}`, with `epistemic` (what is so, for all that the speaker knows), `deontic` (what a rule or a duty requires or permits), `alethic` (what is necessary or possible in itself), `ability` (what somebody or something is able to do) or `other` |
| `QUANT` | `{"force": "all", "domain": "events"}`, with the force `all`, `most`, `typical` (the normal things of the domain, with exceptions), `some` (one thing at least) or `kind` (the kind as a whole, and not its members); the domain is the things that the word speaks of, in your words |
| `NEGC` | `{"claim": <unit id or null>}`: the unit that puts forward the claim that the text denies. The value `null` says that no unit of the text does: nobody puts the claim forward |
| `DEF` | `{"type": "unique"}` for a phrase that presupposes exactly one such thing, as `the sun`; `{"type": "bridging", "anchor": {"para": "p01", "span": [3, 5]}}` for a thing that some earlier words bring with them, as `a house` brings `the door`; `{"type": "familiar"}` for a thing that the reader knows before the text names it |
| `CMP` | `{"standard": {"para": "p01", "span": [3, 5]}}` for a standard that some words of the text name, or `{"standard": "the old tool"}`: the standard in your words, if no words of the text name it |
| `EX` | `{"general": <unit id or null>}`: the unit with the general claim that the example is an instance of. The value `null` says that no unit of the text has this claim |
| `QUOTE` | `{"source": "smith2020"}`: the citation key of the source of the quoted words. The value `null` says that the text names no source for the words |
| `CITE` | `{"claim": <unit id or null>}`: the unit with the claim that the citations of the sentence support. The value `null` says that they support no claim of the text |
| `RANGE` | `{"scale": "time"}`: the scale that joins the two ends of the range, in your words, as for `from 1990 to 2000`. The value `null` says that no scale joins them: the two ends are two things, and the words name them as if they were the ends of a range |
| `TERM` | `{"type": "defined", "unit": <unit id>}` for a term that a unit of the text defines; `{"type": "background"}` for a term that the text takes as known, with no definition; `{"type": "sense", "sense": <sense id>}` for one of the senses that the lexicon gives to the term |

The relations are `inference` (the text offers the first as a reason to accept the second), `explanation` (the text says why the second is so), `condition`, `concession`, `contrast`, `temporal`, `purpose`, `elaboration`, `instance` (the first is an example of the second), `restatement`, `alternative`, `addition` and `none`. Where a second reading is open to a careful reader, give it in the field `alts` of the answer, with `"status": "live"`, or `"remote"` for a reading that is possible and not probable. If the question does not apply, answer `{"na": "other-sense"}` (the form has another sense here) or `{"na": "quoted"}` (the form is in quoted words). `CONN` and `QUEST` take `quoted` only. For a `SCOPE`, answer `{"na": "other-sense"}` if fewer than two of its items bear scope in the sentence. For a `NEGC`, give this answer if the words after the negation do not correct a denial, as in `not only ... but also`. For a `TERM`, give it if the word is not the technical term there. For a `RANGE`, give it if the words give no range.

The argument `map` has the argument map of the reading: what the text argues, in your words.

```json
"map": {"props": {"P1": {"gloss": "Each event has some cause.", "kind": "claim"},
                  "C1": {"gloss": "One thing caused each event."}},
        "steps": [{"id": "s1", "prems": ["P1"], "concl": "C1", "mode": "deductive",
                   "marker": "O:p01:CONN:6", "ctx": "root"}],
        "attacks": [{"id": "a1", "src": "s2", "tgt": "s1", "how": "undercut"}],
        "thesis": "C1"}
```

- A step can have a scheme, with the slot of the scheme that each of its premises fills: `"scheme": "expert", "slots": {"P1": "expert", "P2": "said"}`. Such a step can raise critical questions of the scheme, each by its number: `"raised": [2, 5]`. The section `Schemes` has the list of the schemes, of their slots and of their questions.
- A proposition has an id, a gloss and a kind: `claim`, `definition`, `observation`, `value` or `other`. A proposition with no kind is a claim. A unit names the propositions that it expresses in its field `props`.
- A step offers its premises as reasons to accept its conclusion. Its mode is `deductive` or `defeasible`. Its marker is the obligation of the kind `CONN` that the reading answers with an inference: the connective signals the step. A step that the text does not signal has `"marker": null`, so the field is necessary. Two steps can have one marker. The context of a step is `root`, or the id of a unit with the force `suppose`.
- An attack says that the step `src` attacks the step `tgt`. It denies the conclusion of the target (`rebut`), it denies that the premises support the conclusion (`undercut`), or it denies a premise (`undermine`): the field `on` then names the premise. Only an attack that undermines has the field `on`. Its premise is a premise of the target that no step argues for: to deny a premise that a step argues for, give an attack on that step.
- The thesis is one proposition.
- In a reading with a map, each inference has a step: an obligation that the reading answers with an inference is the marker of one step at least. If not, the reading has the finding `READ-INFER-NOSTEP`. A reading with no map has no layer L5, and no such finding.
- A proposition, a step or an attack takes the place of the stored item with its id, and the thesis takes the place of the stored thesis. Send the answer of the type `inference` before the step that has its obligation as the marker, or in the same call.

The argument `forms` has the forms of the propositions of the map (layer L6): what each proposition says, in a language of logic.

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

- The signature declares each symbol of the forms. A predicate has the number of its arguments and a template that says it in English: `{0}` is the place of the first argument. Give the template a place for each argument, and no other place. A constant has the words that name its thing. A symbol is a letter of ASCII, and then letters of ASCII, digits and `_`. The words `all`, `ex`, `box`, `dia`, `true` and `false` are no symbols. A symbol is a predicate or a constant, and not the two. A modality is one sense of "necessary" and "possible", such as what a person knows or what a rule requires. It has a name, a frame condition (`frame`: `K`, `T`, `S4`, `S5` or `KD45`) and two templates: `box` says that a thing is necessary in this sense, and `dia` says that it is possible. Each of the two templates has the place `{0}` for the thing, and no other place: `{"modals": {"know": {"frame": "S5", "box": "the author knows that {0}", "dia": "for all that the author knows, {0}"}}}`.
- A form is text in ASCII. `~` is "not", `&` is "and", `|` is "or", `->` is "if ..., then ..." and `<->` is "if and only if": each binds less than the one before it. `all x. ...` and `ex x. ...` are the quantifiers, and `all x, y. ...` binds two variables. The part after the full stop goes as far to the right as it can, so put a quantifier in brackets if a connective comes after its part. An atom is a predicate with its terms (`Causes(c, e)`), a predicate with no argument (`Rain`), `a = b`, `a != b`, `true` or `false`. A term is a variable of a quantifier around it, or a constant of the signature.
- `box` and `dia` are the modal operators. A name in square brackets is the name of a modality of the signature: `box[know] Rain` says that it is necessary in the sense of `know` that it rains, and `dia[know] Rain` says that it is possible. An operator with no name has the first modality of the signature, in the order of the names. A signature with no modality has no modal form.
- An alternative is another form that a careful reader could give to the words, with the status `live` or `remote`.
- A liberty is a simplification that the form makes: `tense-dropped`, `domain-restricted`, `generic-as-universal`, `conditional-as-material`, `donkey-as-universal`, `definite-as-unique-existential`, `definite-as-constant`, `plural-as-distributive`, `event-reified`, `attitude-as-atom`, `vague-as-sharp`, `or-as-inclusive`, `or-as-exclusive` or `modal-dropped`. Another liberty is `{"other": "<a note that says which>"}`.
- The lexical map links a symbol of the form to the words that express it. A symbol with no words in the text is implicit: `{"sym": "Before", "implicit": true}`. Give an entry for each symbol of the form and of its alternatives. The words of an entry are in a unit that expresses the proposition: name the proposition in the field `props` of this unit.
- A proposition that you cannot state in the language has `"form": null` and a reason, and no other field.
- A bridge premise is a premise that the text does not state, and that a step needs: `bridges` has, for the id of a step, the forms that you propose for its gap. Give a bridge premise for a step with the finding `LOG-GAP`, if you see what the author takes as given. Do not give the conclusion of the step, or the conditional from its premises to its conclusion: such a premise closes each gap. `check` says what each bridge premise does to the gap.
- A symbol takes the place of the stored symbol with its name, the form of a proposition takes the place of its stored form, and the bridge premises of a step take the place of the stored ones of this step: an empty list removes them. The stored form of a proposition goes with the proposition, and the stored bridge premises of a step go with the step: with an id of `remove`.

`doc_status` says where each reading is. Its text has a line for each reader, for example `Layer reading of the reader b1: open for p02; absent for p03.` A paragraph is `open` while an obligation of it has no answer, and `absent` if the reading has no unit and no answer in it, which is no fault. `report` gives the findings of each reading: a sentence or a clause with no unit (`READ-COVER`) and an obligation with no answer (`OBL-OPEN`), in the paragraphs that the reading reads, and an inference with no step in a reading with a map (`READ-INFER-NOSTEP`). Its section "Readers" has the record of each reader.

An error rejects the reading, and the server does not store it: an id that names two things (`READ-WF-ID`), a name of a unit, of a chain, of a proposition or of a step that the reading does not have, a marker of a step that is no inference of the reading, a slot of a step for a proposition that is no premise of it, or a critical question that the scheme of a step does not have (`READ-WF-RESOLVE`), words that the paragraph does not have (`READ-WF-SPAN`), a context that is no earlier supposition (`READ-WF-CTX`), an attack that does not have the form of its way (`READ-WF-ATTACK`), a `fresh` reader that saw more than a blind packet (`READ-WF-READER`), a symbol that is a predicate and a constant, or a template that does not have a place for each argument of its predicate and no other place (`READ-WF-SIG`), a text that is no form of the language for the signature (`READ-WF-FORM`: the finding says what is wrong, and at which character of the text, from 0), a form of a proposition that the map does not have, or an entry of a lexical map for a symbol that the signature does not have (`READ-WF-RESOLVE`), a symbol of a form with no entry in the lexical map, or an entry whose words are in no unit that expresses the proposition (`READ-WF-LEX`), units that overlap (`READ-COVER`), an antecedent after its word in an answer without `"cataphoric": true` (`OBL-ANTE`), an order of scope with a word that is the first word of no item of its obligation (`OBL-ORDER`), and a sense that the lexicon does not give to the term of its obligation (`OBL-SENSE`). An answer to no obligation is a warning (`OBL-UNKNOWN`): correct the id, or remove the answer.

### The map in Argdown syntax

`report` with the format `argdown` gives the argument map of each reading as an Argdown document (argdown.org), and no finding. Use it to look at a map in a tool that draws Argdown. The document has a section for each reader with a map:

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

A proposition is a statement with its gloss, and the title has the name of the reader. The thesis has the tag `#thesis`. A step is an argument with its premises, its mode and its conclusion. An attack is a relation below the step that attacks: `->` to the conclusion of a step that it rebuts, `->` to the premise that it undermines, and `_>` to a step that it undercuts.

## Schemes

A step of the argument map can have a scheme: the pattern of reasoning that it follows. Give the name of the scheme in the field `scheme` of the step, and the slot that each premise fills in the field `slots`: for the id of a premise, the name of its slot. A slot is the part that a premise plays in the scheme.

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

- A scheme needs some slots. If no premise of the step fills a necessary slot, the argument needs a premise that the text does not state: the check `ARG-SLOT-OPEN` of tier T3 says so. Do not invent a premise to fill a slot.
- Each premise of a step with a scheme has one slot of the scheme. A premise with no slot, and a premise with a slot of another scheme, is a fault of the form of the step (`ARG-SHAPE`). A slot for a proposition that is no premise of the step is an error of the reading (`READ-WF-RESOLVE`).
- A step has six premises at most. A step with more premises is two steps or more: some of its premises support a claim between them and the conclusion.
- The scheme is optional. A step with no scheme has no check of its slots. Give a scheme if the text shows the pattern: do not give the scheme that makes the argument good.

A scheme has critical questions: the questions that a careful reader asks about a step of the scheme. The schemes `deduction`, `definition` and `rule` have none. A reader raises a question about a step in the field `raised` of the step, by the number of the question: `"raised": [2, 5]`.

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

- Raise a question only if the text leaves it open and the answer matters to the conclusion. If you raise each question, each step is out, and the result says nothing.
- Do not raise a question that the text answers.
- A question brings an attack on a premise (`undermine`), on the inference from the premises to the conclusion (`undercut`) or on the conclusion (`rebut`).
- A question that a reader raises about a step of the author is the finding `ARG-CQ` of tier T3. In the second labelling of the steps, the question takes its step out: the section `Coherence checks` describes the labels.
- A number that is no number of a question of the scheme, and a question of a step with no scheme, are errors of the reading (`READ-WF-RESOLVE`).

## Blind reader

A blind reader has the text and nothing else, so its reading shows what the words say to a careful reader. The drafting session does not make this reading: it starts a new agent, and gives it the handle of the document and the task to read as a blind reader. The new agent has no other text about the document, and it calls only `guide`, `blind_packet`, `words`, `obligations` and `reading_put`. The topic `read-blind` of `guide` is its protocol.

1. `blind_packet` with the handle. The result is the packet: the record of the reader with a new name such as `b1`, the protocol, and the first paragraphs of the document with their word tables and their obligations. Without the argument `paras`, these are the paragraphs from the start that have about 500 words together.
2. `reading_put` with the record of the reader and the reading of these paragraphs: the chains, the units with their propositions, the answers and the argument map. The reader sends sections until no obligation of the paragraphs is open.
3. `blind_packet` again for the later paragraphs, as the packet says: with the name of the reader in the argument `reader` and the next paragraphs in the argument `paras`. This packet starts at its first paragraph, because the reader has the text before it.

- The level `syntax` adds the rows of the syntax annotation in force for each paragraph that the reader reads. The ids of the rows start at 1 in each sentence: they are not the numbers of the words.
- The packet of a new reader with the argument `paras` has the text from the start of the document to the last of these paragraphs. A paragraph that the reader does not read is context, and the packet has its text only.
- A packet never has the intent sheet, another reading, a finding, an earlier version or the path of a file. It has no HTML comment of the author, and no comment of the reader of a syntax annotation.
- Each call with no argument `reader` makes a new reader. After a revision, a new agent makes the next blind reading, with a new name.

## Intent sheet

The intent sheet is the statement of the author of what the text is to say. Only the side of the author gives it, and a blind reader never sees it. Give it before the blind reading, so that it says what you want to say and not what a reader found.

```json
{"thesis": {"gloss": "Something existed before each other thing.", "at": {"para": "p01", "span": [28, 33]}},
 "claims": [{"id": "c1", "gloss": "Each event has a cause.", "at": {"para": "p01", "span": [0, 5]}},
            {"id": "c2", "gloss": "One thing caused each event.", "supported_by": ["c1"], "at": null}],
 "referents": {"O:p01:REF:21": {"para": "p01", "span": [16, 17]}},
 "opponents": [{"id": "humean", "paras": ["p04", "p05"]}],
 "terms": {"first cause": "the thing that caused each event"}}
```

- Each part is optional. The sheet of a call is the whole sheet: it takes the place of the stored sheet.
- `thesis`: the thesis in your words (`gloss`), and the words of the text that state it (`at`), or `null`.
- `claims`: each claim in your words. Give a claim an `id` if another claim names it in `supported_by`. Give the words of the text that make the claim in `at`, if the text has them. If a claim and each of its supports have places, `diff` compares this support with the steps of a reader who gives an argument map.
- `referents`: what a word refers to, for the words that a reader can take in more than one way. The key is the id of an obligation of the kind `REF`: call `obligations` with the kind `REF` for the ids.
- `opponents`: somebody whose view the text gives and does not hold, with the paragraphs that give the view.
- `terms`: a note about the sense of a term. The term is in lower case.

The next version of a document takes the sheet. A thesis or a claim keeps its gloss and loses its place in a paragraph with another text, and a referent with a word in such a paragraph is no more. The result of `doc_revise` names these paragraphs in a line that starts with `Stale paragraphs of the intent sheet`: give the sheet again with the places of the new text. `doc_status` and `report` say what the sheet has, for example `Intent sheet: a thesis, 2 claims, 1 referent, 0 opponents, 0 terms.`

A sheet with an error is not stored: an id that names two claims or two opponents (`READ-INTENT-ID`), a support that is no claim of the sheet, a paragraph or an obligation that the document does not have (`READ-INTENT-RESOLVE`), and words that the document does not have (`READ-INTENT-SPAN`).

## Comparison

`diff` shows where two readers take the text in different ways, and where a reader does not take the text as the author wants. Call it after the blind reading: with `a: "intent"` and the name of the blind reader in `b`, or with the names of two readers.

| Kind | The two sides agree if |
|---|---|
| `REF` | the two answers give the same type that names no words (`expletive`, `generic`), or the words that the two answers depend on share a word. For a chain, these words are its nearest mention before the word of the obligation, or after it for a cataphoric reference |
| `CONN` | the two answers give the same relation |
| `ATTR` | the two answers give the same holder and the same endorsement, and their extents share 0.8 of the longer one |
| `QUEST` | the two answers give the same type: `open` or `rhetorical` |
| `SCOPE` | the two answers give the same order of the same items |
| `MODAL` | the two answers give the same kind of modality |
| `UNIT` | two units that share one half of the longer one have the same force and the same holder |
| `STEP` | the conclusions of the two steps are at aligned units, and the two sets of premises are equal in the same way: each premise of a step is at a unit that aligns with a unit of a premise of the other step |
| `THESIS` | the two thesis units share one half of the longer one, or the two readers name no thesis |

Two steps of two readers are compared if their conclusions are at aligned units: give each unit the propositions that it expresses, in `props`. A premise that no unit expresses is not in the text, so it aligns with nothing.

An item in which the two sides do not agree is a finding of the check `DIFF-<KIND>`, with what each side says. An answer of a reader with a live alternative is a finding of the same check: it rests on the reading of this reader alone. `report` gives the findings of each comparison of the version: the intent sheet with each reading, and each two readings. Its section "Comparisons" has the agreement of each of them.

A finding has a flag for the independence of its readers. `not-independent`: the finding rests only on readings of the drafting session (`independence: shared`). `corroborated`: two fresh readers found the same thing, each in its own reading. Start with the corroborated findings: they are the best sign that the text is open to a reader. For each finding, read the words first. If a reading is wrong, correct the reading or set `reading-error` with `finding_set`. If the words can say the two things, revise the text. A unit with no aligned unit of the other reader is counted, and it is no finding.

## Coherence checks

`check` runs the checks of tier T3 on the reading of one reader: is the text coherent for a reader with a profile, if this reader takes the text as the reading says? Give the handle, the name of the reader and the tiers `["T3"]`. The argument `profile` names the assumed reader: `specialist`, `layperson` or `sceptic`. Without it, the profile is `specialist`. The checks go through the units of the reading as a reader does: `reader_state` shows what this reader has at a unit.

| Check | Severity | The finding | Its words |
|---|---|---|---|
| `READ-TERM-UNDEF` | error | the text uses a technical term, no unit defines it, and the profile does not have it in its background | the first use of the term |
| `READ-TERM-LATE` | warn | the text uses a technical term that the profile does not have in its background, and a unit defines the term after this use | the first use of the term |
| `READ-TERM-CIRC` | error | definitions form a circle: the definition of each term uses another term of the circle | the first of these definitions |
| `READ-TERM-REDEF` | warn | a unit defines a term again, and its definition is not that of the first unit that defines the term | the second definition |
| `READ-REF-NONE` | error | a word refers to a chain, and the chain has no mention before the word; a cataphoric reference needs a mention after the word | the word |
| `READ-PROM-UNPAID` | warn | the text makes a promise, and no unit delivers it; a promise that the text keeps in another place (`outside`) is no fault | the words of the promise |
| `READ-BACK-MISSING` | error | the text points back, and the reader found nothing that the words point at | the words of the back reference |
| `READ-QUEST-OPEN` | warn | the text asks a real question, and no unit answers it | the question |
| `READ-CLAIM-BARE` | warn for the thesis and for a premise of a step; note for each other claim | the author asserts a proposition and gives no ground for it, and the profile does not accept a claim on the word of the author | the first unit that asserts it |
| `READ-THESIS-NONE` | warn | the reader gave a gist or a map, and neither names a thesis | the document as a whole |
| `READ-ORPHAN` | note | a claim of the author with no ground is in no step of the map, and it is not the thesis | the first unit that asserts it |
| `READ-INFER-UNMARKED` | note | a step with a premise has no marker: no connective of the text signals the inference | the unit that draws the conclusion of the step |
| `READ-MARK-NOINFER` | warn | the reader takes a connective as the sign of an inference, and finds no premise of it | the connective |
| `READ-PREM-LATE` | note | the text states a premise of a step for the first time after the sentence that draws the conclusion of the step | the first unit of the premise |
| `READ-SUPP-OPEN` | warn | no step outside a supposition draws a conclusion from what the text has inside it, or the supposition is open at the end of the text | the unit of the supposition |
| `READ-SUPP-LEAK` | error | the author asserts outside a supposition, and after it, a proposition that the text has only inside the supposition | the first unit that asserts it |
| `READ-OBJ-OPEN` | warn | a step of an opponent attacks a step of the author, and the author gives no reply: no attack on the step of the objection, and no concession of its point | the unit that states the objection |
| `READ-ATTR-UNCLEAR` | warn | a unit gives the view of another holder, and the reader cannot tell if the author holds this view (`endorse: unclear`) | the unit |
| `READ-COMMIT-CLASH` | error | the author is committed to a proposition and to its denial, each outside a supposition; or the logic refutes the commitments of the author that have a form: no situation makes each of them true | the later one of the two units; for the forms, the last unit that makes one of the commitments |
| `READ-BACKGROUND` | note | no fault: the background terms of the profile that the text needs. Without such a term in the profile, the checks give a finding more | the document as a whole |
| `ARG-SHAPE` | warn | the form of a step is not correct: a premise has no slot of the scheme of the step, a premise has a slot that the scheme does not have, or the step has more than six premises | the unit that draws the conclusion of the step |
| `ARG-SLOT-OPEN` | warn | a step of the author has a scheme, and no premise fills a slot that the scheme needs: the argument needs a premise that the text does not state | the unit that draws the conclusion of the step |
| `ARG-CQ` | warn | the reader raises a critical question of the scheme of a step of the author, and the text leaves it open | the unit that draws the conclusion of the step |
| `ARG-THIN` | warn | a step of the author has thin support: it goes from one example or from two examples to a general claim, or the text only promises to show one of its premises | the unit that draws the conclusion of the step |
| `ARG-BARE` | note | an argument of the author rests on the word of the author only: no premise under its last step has a source, an example or a definition, and none is an example, common knowledge or a supposition | the unit that draws the conclusion of the last step of the argument |
| `ARG-STRICT-UNPROVED` | note | the text presents a step as necessary, the step has no certificate of its validity, and an attack on its conclusion or on its inference has an effect on it | the unit that draws the conclusion of the step |
| `ARG-THESIS-OUT` | error if the thesis is out; warn if it is undecided, or if only the critical questions of the reader take it out | the text does not establish its thesis for the reader of the profile | the first unit of the author that expresses the thesis |

The first two checks read the first use of each term: the answer to its obligation of the kind `TERM`. A term is defined at a use if a unit that starts at the words of the use, or before them, defines it: the definition of a term in the sentence of its first use is in time. A definition uses a term if the words of its unit have the term. Two definitions of one term are the same if their units express propositions with the same glosses or, with no proposition, have the same words.

The other four checks read the first answer to each `REF`, `PROM`, `BACK` and `QUEST`. A chain has a mention before a word if one of its mentions starts before the word: give each mention of a chain, and the flag `cataphoric` for a word that refers to a later mention. A reference with a live alternative is a finding of the check `DIFF-REF`, and not of these checks.

The checks of the claims read the propositions of the units: give each unit the propositions that it expresses in `props`, and give the steps of the map. A claim is a proposition that a unit of the author with the force `assert` expresses. It has a ground if a step with a premise concludes it, if a connective gives an example of it, or if another unit defines it, gives a source for it or gives it as what people in general hold. The profile `sceptic` does not accept a claim with no ground, and the profiles `specialist` and `layperson` accept it: `READ-CLAIM-BARE` is a finding for the first one only. The thesis is the thesis of the map, or what the thesis unit of the gist expresses.

The checks of the inferences read the steps of the map. Give each step the obligation of the connective that signals it as its marker, and `"marker": null` for a step that the text does not signal: such a step is a note. A step draws its conclusion at the conclusion unit of the answer to its marker, or at the last unit that expresses its conclusion. A premise is late if its first unit starts after the sentence of this unit.

The checks of the suppositions read the contexts. Give each unit that holds under a supposition the id of the unit with the force `suppose` in `ctx`, and give each step that is drawn under the supposition the same context. The step that draws a conclusion from the supposition has an outer context: for `Suppose A. Then B. So if A, then B.`, the step from `B` to `if A, then B` is in the context `root`. With no such step, the supposition is open (`READ-SUPP-OPEN`). A unit outside the supposition that asserts `B` takes it out of the supposition (`READ-SUPP-LEAK`).

The checks of the dialectic read the views of the holders. A step whose conclusion a unit of another holder expresses is a position of an opponent: give it as a step, with no premise if the text gives none. An attack of this step on a step of the author is an objection. The author replies with a step that attacks the step of the objection, or with a unit of the force `concede` that expresses its conclusion. The author denies a proposition with a unit of the force `deny`, or with `"endorse": "no"` in a unit that reports the view of another holder: the same proposition in a unit that the author asserts is then a clash.

The checks of the support read the steps of the author with a premise that the text presents as defeasible (`"mode": "defeasible"`). A step that the text presents as necessary is as good as its premises, and the checks of the claims read them. A premise is an example if it has the slot `case` of a step with the scheme `example`. The text only promises to show a premise if no step argues for it and each unit that expresses it has the force `promise`. A premise under a step is a premise of the step, or a premise of a step that argues for a premise under it. Such a premise with no argument is the word of the author if only the author holds it, each time with no ground, or if no unit expresses it. A premise that a unit gives as an example (the force `exemplify`) is no such word. `ARG-BARE` is for the last step of an argument, so an argument has one note and not one for each of its steps.

The result has the labels of the steps of the map, in the line `Steps` and in the field `steps`. A step is `in` if each step that attacks it is `out`, and if each of its premises that the map argues for has an argument that is `in`. A step is `out` if a step that attacks it is `in`, or if each argument for one of its premises is `out`. Each other step is `undecided`: two steps that attack each other, for example, and the steps of a circle. So an objection with no reply takes out the step that it attacks, with each step that needs this step, and an attack of the author on the step of the objection puts them in again. There are two labellings. The first one has the attacks of the map: what the text itself gives. The second one has an attacker more for each critical question that the reader raises, so the step of the question is `out`. The line names each step that is not `in`. A step that the logic refutes is `out` from the start, in the two labellings, and the line names it: `A step that is not valid is out: s1.` The labelling reads the verdicts of tier T4 for the forms of the reading (see "Validity checks"), also in a response of tier T3 only.

```
Steps: 3. Under the attacks of the map: s1 out; each other step is in. With the critical questions that the reader raises: o1 out; each other step is in.
```

Here the step `o1` of an opponent attacks the step `s1`, and the text gives no reply. The reader raises a critical question about the step `o1`, so with the questions the step `o1` is out and the step `s1` is in. The labels are no findings.

`ARG-THESIS-OUT` says that the text does not establish its thesis for the reader of the profile. A proposition with no argument is established if the profile accepts one of its grounds: the profile `sceptic` does not accept the word of the author. A proposition with an argument is established only if a step that argues for it is `in`, and each premise of that step is established: a claim with an argument that fails is not established. What the text has inside a supposition holds for the steps that use it, so a step that draws the conclusion of a supposition can establish that conclusion. A supposition is no ground for the thesis itself, and a step under a supposition does not establish the thesis. The thesis is the thesis of the map, and what the thesis unit of the gist expresses.

- The finding is an error if the thesis is out: it is not established, and it is not established if each undecided step is taken as `in`.
- The finding is a warning if the attacks of the map do not decide. Two steps that attack each other are `undecided`: if an objection attacks a step and the author answers only with that step, nothing decides between the two.
- The finding is a warning if the thesis is established under the attacks of the map, and not with the critical questions that the reader raises.
- The message names the propositions that the thesis rests on, down to the first one with a fault, and that fault: `The thesis C2 "One thing was before each other thing." is not established: it rests on C1 "One thing caused each event.", and the only step that concludes C1, s1, is out.`

`ARG-STRICT-UNPROVED` is about a step that the text presents as necessary (`"mode": "deductive"`). Such a step is strict if the checks of the logic prove it, and an attack that rebuts or undercuts has no effect on a strict step: only an attack on a premise has one. The labelling reads the verdicts of tier T4: a step with the verdict `valid` is strict, and a step that is not valid is `out` from the start. A step with no verdict has no certificate, and such an attack has an effect on it: a proposition of the step has no form, or the proof of the step has no run. Give the forms with `reading_put`, and call `check` with the tier T4 to run the proof. The note names the attacks. A step with no such attack has no note.

`READ-BACKGROUND` is no fault. It lists the background terms of the profile that the text needs: the terms that the text uses and does not define in time. A reader who does not know such a term has a finding at its first use. Read the list to see what the text asks of its reader.

An obligation with no answer blocks the tier for its paragraph. The result has the line `Not checked: p02 (1 open obligation).` and no finding at the words of such a paragraph: give each answer with `reading_put`, and call `check` again. A reading with a fault of its form has no part in the tier.

```
Checks of tier T3 on the reading of b1, for the profile sceptic.
The reading has units or answers for each paragraph.
Checks: READ-TERM-UNDEF, READ-TERM-LATE, READ-TERM-CIRC, READ-TERM-REDEF, ...
Found: 1 finding.
F-0001 READ-TERM-LATE warn p01 [1, 2) "machine": The text uses the term "machine" here, and it defines the term later, in the unit d9: p02 [22, 30) "A machine is a device that someone made". Readers: b1.
Repairs:
- READ-TERM-LATE: Move the definition before the first use of the term. Say at the first use that the definition comes later.
```

The line `Checks` names the checks of the tier, so a result with no finding says what it covers. The lines after `Repairs:` say what an author can do about a finding of each check that the result lists. Each finding has the flag for the independence of its readers. For each finding, read the words first. If the reading is wrong, correct it with `reading_put` or set `reading-error` with `finding_set`. If the text is at fault, revise it. If the readers of the text know a term, the owner adds it to the background of the profile.

`report` has the findings of tier T3 too, for each reading of the version, and `doc_status` counts them. The two tools take the same argument `profile`, and the profile `specialist` without it. The section "Checks" of the report has the line `Tier T3: the profile specialist; the readings of b1.` and, if an open obligation blocks a paragraph, the line `Paragraphs that tier T3 does not read: b1 for p02 (1 open obligation).` A finding has one id in each tool, and a decision about it stays when the profile changes.

## Validity checks

`check` with the tier `T4` in `tiers` gives a verdict to each step that the text presents as necessary: each step of the argument map with the mode `deductive`. Give the forms of the propositions with `reading_put` first (the section "Readings"). The verdict of a step is `valid` (its premises entail its conclusion), `invalid` (a situation makes each premise true and the conclusion false) or `unknown`.

- `valid` has a certificate: the truth table of propositional reasoning (`table`), a proof that Lean checked (`script`), or premises that are inconsistent (`trivial`).
- `invalid` has a countermodel (`model`): a finite model with four things at most.
- `unknown` has a stage: a proposition of the step has no form (`unformalised`), the step has a modal operator, and a form of the step has a term, an equality or a quantifier (`unsupported`), the proof of the step has no run (`pending`), or the search found no countermodel and the proof gave no result (`budget`).

The line `Commitments of the author` and the field `commitments` say what the tier knows of the commitments of the author: the propositions with a form that the text asserts (`props`) or denies (`denied`) outside a supposition, and the consistency of their forms. The tier runs step 2 of the verdict procedure on these forms: a model shows that they are `consistent`, and the truth table or a proof that Lean checked shows that they are `inconsistent` (`by`). With no answer, the consistency is `unknown`, with the stage at which the procedure stopped. If the commitments are inconsistent, the check `READ-COMMIT-CLASH` of tier T3 has a finding at the last unit that makes one of them. The tier can ask for one proof file more: the file that says that the commitments are inconsistent. Repair the text, or correct a form that says more than its sentence says.

The lines `Forms in words` and the field `renderings` have each form of the reading in controlled English, with the units that express its proposition and their text. Read each line: if the form says more than the words of its unit, or less, correct the form with `reading_put`. A reader who did not write the forms sees such a difference best.

This reader is a reviewer: a new agent, with the protocol of the topic `review-forms`. Give the reviewer the handle, the name of the reader with the forms, a name for its own reader, and the lines `Forms in words`, and nothing more of the reading. For each form, the reviewer answers one question: does the form say what the words of its unit say? The answers go to the section `reviews` of a reading of the reviewer, with `reading_put`: `{"b1": {"P1": {"say": "<the form in words>", "answer": "more", "note": "<why>"}}}`. The field `say` has the words of the line as they are, and the answer is `same`, `more` (the form says more than the words), `less` or `different`. The record of the reviewer has a name of its own, such as `r1`, the role `formaliser`, `readings` in the field `saw`, and the independence `shared`. Call `check` again on the reading with the forms: an answer other than `same` is a finding of `LOG-ROUNDTRIP`. After a change of a form, its review is for another form: the line `Reviews of another form` names it, and the reviewer reviews the new form.

A proof can use much time. To run the proofs of some steps only, give their ids in the argument `steps`: `check` with `steps: ["s2"]` runs the proofs of the step `s2`, and each other step that needs a proof stays `unknown`. The verdicts and the findings are the same with this argument and without it.

`report` and `doc_status` have the findings of tier T4 too, for each reading with forms. They run no proof file: if a step waits for a proof, the report says `Tier T4 waits for the run of a proof file`, and the next call of `doc_status` is `check`. Call `check` with the tier T4 for the reader, and then call `report` again.

The line `Restatements` and the field `restated` have each pair of units that are held to say one thing, with what the forms say of the second unit: `same`, `stronger`, `weaker`, `unrelated` or `unknown`. A pair is two units that the reading joins with the relation `restatement`, or the units at two places to which another reader gives one proposition.

The field `steps` of the result has the verdict of each such step, with the consistency of its premises, the premises that its conclusion does not need (`idle`), the verdict of the step with each live alternative of its forms (`alternatives`), the verdict of a step that is not valid with one symbol for two symbols of one word (`identified`), the frame conditions that the verdict of a modal step assumes (`frames`), and the liberties of its forms: the simplifications that the verdict rests on.

| Check | Severity | The finding | Its words |
|---|---|---|---|
| `LOG-INCONSISTENT` | error | the premises of a step are inconsistent: the truth table or a proof shows that no situation makes each of them true. The step is valid for a trivial reason, and it gives no support to its conclusion | the marker of the step |
| `LOG-IDLE` | note | the conclusion of a valid step does not need one of its premises: the other premises of the step entail the conclusion | the marker of the step |
| `LOG-CIRCULAR` | note | the conclusion of a valid step is one of its premises, or it has the form of one of its premises; or valid steps form a circle, in which each step has a premise that another step of the circle concludes | the last unit that expresses the conclusion of the step, or of the first step of the circle |
| `LOG-GAP` | error | a step is not valid: in one situation, each premise is true and the conclusion is false. The message has this situation in words: its things, and each atomic fact | the marker of the step |
| `LOG-ALT` | warn | a live alternative of the form of a proposition changes the verdict of a step: with it, a step that is not valid is valid, or a valid step is not valid | the first unit that expresses the proposition |
| `LOG-EQUIVOC` | warn | a step that is not valid is valid with one symbol for two symbols that the reading gives to one word in two places: the step works only if the word means one thing in the two places | the later of the two places of the word |
| `LOG-DRIFT` | warn | two units are held to say one thing, and with the forms of the reading the second unit says more, says less, or says another thing | the second unit |
| `LOG-ROUNDTRIP` | warn | a reader who did not write a form says that the form says more than its words, less, or another thing (the round-trip review) | the first unit that expresses the proposition |
| `LOG-UNKNOWN` | note | a step that the text presents as necessary has no verdict. The message and the field `stage` of the evidence say why: a proposition of the step has no form (`unformalised`), the step has a modal operator, and a form of the step has a term, an equality or a quantifier (`unsupported`), the proof file of the step has no run (`pending`), or the search found no countermodel and the run gave no proof (`budget`) | the marker of the step |

```
Checks of tier T4 on the reading of b1, for the profile sceptic.
The reading has units or answers for each paragraph.
Steps: 2. Under the attacks of the map: s1 out, s2 out. With the critical questions that the reader raises: the same labels. A step that is not valid is out: s1.
Verdicts: s1 invalid (countermodel with 2 things; valid with the alternative 1 of P1), s2 unknown (no proof).
Commitments of the author: 4 with a form; consistent (model with 1 thing).
Forms in words: 4.
- P1, p01 [0, 5) "Every event has a cause": for each thing x: if x is an event, then (for some thing y: y caused x).
- C1, p01 [7, 14) "there is something that caused every event": for some thing x: for each thing y: if y is an event, then x caused y.
- P2, p01 [15, 26) "If something caused every event, it existed before anything else": for each thing x: if (for each thing y: if y is an event, then x caused y), then (for each thing y: if y is not x, then x existed before y).
- C2, p01 [28, 33) "something existed before anything else": for some thing x: for each thing y: if y is not x, then x existed before y.
Checks: LOG-INCONSISTENT, LOG-IDLE, LOG-CIRCULAR, LOG-GAP, LOG-ALT, LOG-EQUIVOC, LOG-DRIFT, LOG-ROUNDTRIP, LOG-UNKNOWN.
Found: 4 findings.
F-0001 LOG-ALT warn p01 [0, 5) "Every event has a cause": The step s1 is valid if P1 "Each event has some cause." is read as its alternative 1: "for some thing x: for each thing y: if y is an event, then x caused y". The reader gave this alternative as live. Readers: b1.
F-0002 LOG-GAP error p01 [6, 7) "So": The conclusion C1 "One thing caused each event." of the step s1 does not follow from its premise P1 "Each event has some cause.": in one situation, the premise is true and the conclusion is false. The situation has 2 things: a and b. a caused a. b caused b. a is an event. b is an event. Each other atomic statement is false. Readers: b1.
F-0003 LOG-CIRCULAR note p01 [7, 14) "there is something that caused every event": On the reading that makes the step s1 valid (the alternative 1 of P1), the conclusion C1 says what its premise P1 says: the two have one form. The step is then valid, and it gives no new support to its conclusion. Readers: b1.
F-0004 LOG-UNKNOWN note p01 [27, 28) "Therefore": The step s2 has no verdict: the truth table does not show that the step is valid, no model with 4 things or less is a countermodel, and the run of the proof used its time. Readers: b1.
Repairs:
- LOG-CIRCULAR: Give a reason for the conclusion that does not rest on the conclusion. If the sentence only says a premise again, do not present it as a conclusion.
- LOG-GAP: State the premise that the step needs, and give a reason for it. Remove the sign of the inference, and give another reason for the conclusion. If a form does not say what its sentence says, correct the form with reading_put.
- LOG-ALT: Say in the text which of the two things the sentence means. If the sentence cannot have the other form, give the alternative the status remote with reading_put.
- LOG-UNKNOWN: If a proposition of the step has no form, give its form with reading_put. If the step is too large for the checks, state the steps between its premises and its conclusion. If the text does not present the conclusion as necessary, give the step the mode defeasible.
```

A finding is at the connective that signals its step, or at the last unit that expresses the conclusion of a step with no marker. An obligation with no answer blocks the tier for its paragraph, as for tier T3. For `LOG-INCONSISTENT`, read the premises: if the text says what the forms say, the text is at fault; if not, correct a form with `reading_put`. For `LOG-UNKNOWN` with the stage `unformalised`, give the form of each proposition that the message names. For `LOG-ALT`, a sentence has two readings, and the step is valid with one of them only: the author says in the text which reading is correct. If the sentence cannot have the other reading, give its alternative the status `remote`. For `LOG-EQUIVOC`, the reading gives two symbols to one word, and the step is valid only with one symbol for the two: if the word means two things, the author uses two words or states the premise that connects the two things. If the word means one thing, give its two places one symbol with `reading_put`. The tier finds the word from the entries `lex` of the forms: with a syntax annotation, two forms of one word, such as `cause` and `caused`, are one word. For `LOG-DRIFT`, two places of the text are held to say one thing, and the forms say that they do not: read the two sentences, and use the words of one place in the other place. To mark a restatement, answer its connective with the relation `restatement`. If the two places say one thing, give their units one proposition, or correct a form. For `LOG-ROUNDTRIP`, read the words and the form in words: correct the form, or change the words if the form says what you mean. For `LOG-IDLE`, see if the text needs the premise for another reason, or if a form says less than its sentence. For `LOG-CIRCULAR`, the text gives its conclusion as a reason for itself: read the two sentences, and decide if the forms say what they say. A finding of `LOG-CIRCULAR` is at the unit of the conclusion.

A step can need a proof that Lean checks. The server runs Lean on the proof of such a step, with 20 seconds for each proof, and it keeps the run: a second check does not run the proof again. The argument `budget` gives another number of seconds for each proof, 600 at most. Give a larger budget if a message says that the run of a proof used its time. If a step has the stage `pending`, the server has no Lean, and it ran no proof.

A step with a modal operator is a modal step. The tier reads it for Kripke models: a situation has possible worlds, a letter is true or false in each world, and each modality has a relation that says which worlds are possible from a world. `box` says that its part is true in each possible world, and `dia` says that its part is true in one possible world at least. The frame condition of a modality is an assumption of each verdict about a step with this modality:

| Condition | What it assumes |
|---|---|
| `K` | nothing |
| `T` | what is necessary is so |
| `S4` | `T`, and what is necessary is necessary of necessity |
| `S5` | `S4`, and what is possible is necessary to be possible |
| `KD45` | what is necessary is possible, what is necessary is necessary of necessity, and what is possible is necessary to be possible. What is necessary can be false |

The record of a modal step has the conditions of its modalities in the field `frames`, and the line of the verdicts has them: `s1 valid (proof that Lean checked; know as S5)`. The countermodel of a modal step is a Kripke model with four worlds at most. The message of `LOG-GAP` names its worlds (`w1`, `w2`, and so on), the world of the step, the letters that are true in each world, and the worlds that are possible from each world for each modality. The messages of `LOG-GAP` and of `LOG-INCONSISTENT` have the frame conditions too: `The verdict assumes the frame condition S5 for the modality know.` With another frame condition, the verdict can be another one: give the condition that the sense of the words has.

This build reads modal steps with letters only: a letter is a predicate with no argument. A step with a modal operator and with a term, an equality or a quantifier in one of its forms has the verdict `unknown`, with the stage `unsupported`. The tier reads the commitments of the author and the pairs of units that are held to say one thing in the same way. If their forms have a modal operator and letters only, the answer is about Kripke models, and it has the frame conditions that it assumes: in the field `frames` of the commitments and of a pair, in the line of the commitments, and in the messages of `LOG-DRIFT` and of `READ-COMMIT-CLASH`. With a modal operator and with a term, an equality or a quantifier in one of these forms, there is no answer. In a certificate, a modal step has a theorem for its frame conditions and a theorem for its verdict. The theorem of the verdict states the modal entailment for these conditions.

For `LOG-GAP`, read the situation of the message: it makes each premise of the step true and its conclusion false. The message says too what each bridge premise of the reading does to the gap: `Bridge premise 1 ("...") closes the gap: with it, the step is valid.` Such a premise is what the text needs to state. See if the sentences of the text permit this situation. If they do, the text needs a premise that it does not state, or the conclusion does not follow. If they do not, a form says less than its sentence: correct the form with `reading_put`, and call `check` again.

## Certificate

A certificate is a Lean file that states the result of each check of a version as a theorem, for the reading of one reader. Lean checks the file with its kernel. So the results do not rest on the compiled code of the checker: they rest on the definitions of the checks, on the kernel of Lean and on three axioms (`propext`, `Classical.choice`, `Quot.sound`).

A theorem states the result as it is. A certificate of a text with an open obligation says that the obligation is open, and a certificate of a text with a step that is not valid has the theorem `step_<id>_invalid`. A certificate is no sign of a text with no fault: read what each theorem states.

1. Call `check` with the tier `T4` for the reading, if the reading has forms. A step that needs a proof has its verdict from this check, and a step with no verdict has no theorem.
2. Call `certify` with the handle and the name of the reader. The result has the handle of a job, for example `essay-3f9a@v001#1a2b3c4d`, each theorem with the result that it states, and each step with no theorem with the reason.
3. Call `job` with the handle of the job. While the state is `running`, call it again later: Lean takes about 10 seconds for one paragraph, about 40 seconds for a text of 400 words and about 3 minutes for a text of 2,000 words. The server stops a run after 10 minutes, so certify a longer document in parts.
4. When the state is `certified`, the result has the certificate.

| State of a job | Meaning | What to do |
|---|---|---|
| `running` | Lean checks the file | call `job` again later |
| `certified` | Lean accepted the file, and each theorem is proved with the three permitted axioms only | read the theorems |
| `failed` | Lean did not accept the file, or a theorem is not proved. The text names the state of each theorem and the start of the output of Lean | if a reading, an annotation or the lexicon changed after `certify`, call `certify` again |
| `stopped` | the run used its time | call `certify` again when the server has no other work |
| `lost` | the server stopped before the end of the run | call `certify` again |

The theorems of a certificate:

| Theorem | What it states |
|---|---|
| `cover_ok` | the blocks, the tokens and the words fit the source: no byte is left out or read twice |
| `syntax_wf` | each syntax annotation in force is a correct annotation of the words of its paragraph |
| `doc_is` | the paragraphs of the document: the words, the sentences and the quoted words of each block of text |
| `obligations_are` | the obligations that the document raises |
| `reading_wf`, `reading_scope` | the reading has no fault of its form; the paragraphs that it reads |
| `open_obligations` | the obligations with no answer, in the paragraphs that the reading reads |
| `style_idle` | the style rules that do not run: a rule that is off, and a rule that needs a layer that the version does not have |
| `audit_clarity` | the audit of the pack `clarity`. The pack has the theorem `style_clarity` only if each paragraph has a syntax annotation in force and the lists of the audit are empty |
| `style_<pack>` | the rules of the pack that have a finding, for the document as the reader of the reading reads it |
| `step_<id>_forms`, `step_<id>_valid`, `step_<id>_invalid` | the forms of a step that the text presents as necessary, and its verdict: the premises entail the conclusion, or they do not. Each live alternative of a form has the theorems `alt_<id>_<n>_...` |
| `commitments_forms`, `commitments_clash` | only if the commitments of the author are inconsistent: their forms, and the inconsistency |
| `labels`, `labels_questions` | the label of each step of the map: under the attacks of the map, and with the critical questions that the reader raises |
| `trace_<profile>` | the findings of the coherence checks for the reader of each profile: the check, the severity and the place of each finding |

A certificate does not say that the reading is right. The reading is the work of a reader, and the certificate is about the text as this reader reads it. It does not say that the lexicon is complete.

After Lean accepted the file, the server replays it with the kernel checker of the toolchain: a second check of each declaration of the file and of the modules that it imports. This takes about one minute more, and the job is `running` during it. The text of `job` has a line with the result. A replay that the checker does not accept makes the job `failed`.

The server keeps the certificate file in `cert/Cert.lean` of the version, and the certificate in `cert/certificate.json`: the state, the versions of the checker and of Lean, the hashes of the source, the reading and the lexicon, each theorem with its state and its axioms, the time of the run, and the result of the replay. A version has one certificate. A second call of `certify` for the version replaces it, and stops a job of the version that still runs. The server runs one Lean job at a time: while Lean checks a certificate file, a call of `check` that needs a proof waits.

## Reader state

`reader_state` gives the state of a reader after one unit of a reading: what the reader has at this place of the text, if the reader takes the text as the reading says. Use it to see why a place of the text is hard for a reader: what is open there, and on what each claim rests. Give the handle, the name of the reader of the reading, the name of a profile and the id of a unit. The last unit of the reading gives the state at the end of the text.

A profile is the reader that the state is for: `specialist`, `layperson` or `sceptic`. A profile accepts some sorts of ground as support. The profiles `specialist` and `layperson` accept each sort but `supposed`. The profile `sceptic` accepts only `background`, `defined`, `argued` and `sourced`: it does not accept a claim on the word of the author.

| List of the state | Content |
|---|---|
| Defined terms | the technical terms that the text has defined: a term is defined from the unit that the reading names in its answer to the `TERM` |
| Chains | the chains that the text has introduced: a chain is in the state from the first unit that has one of its mentions |
| Commitments | who takes which proposition to be so, or to be not so, and on which ground. A commitment needs a unit that expresses a proposition: give the propositions in `props` |
| Open suppositions | the units with the force `suppose` whose context has not ended, the innermost first |
| Open questions | the real questions with no answer yet |
| Open promises | the promises that the text has not kept yet. A promise that the text keeps in another place is not open |
| Objections with no reply | the attacks of a step of an opponent on a step of the author, with no attack of the author on that step and no concession yet |

The ground of a commitment is the first of these that is the case:

| Ground | The case |
|---|---|
| `supposed` | the unit has the force `suppose`, or it is in the context of a supposition |
| `defined` | the unit has the force `define` or `stipulate` |
| `argued` | a step of the map with a premise concludes the proposition. The text names the first such step |
| `sourced` | the unit reports a view that the author endorses |
| `background` | the holder of the unit is `common` |
| `exemplified` | a connective has the relation `instance` from a unit to a unit that expresses the proposition |
| `bare` | none of these: the word of the holder |

A unit with the force `deny` commits its holder to the denial of its propositions, and the text has the word `not` before the proposition. A unit with the force `report` commits the holder of the view. It commits the author too if the author endorses the view, and it commits the author to the denial if the author does not endorse it. A unit with the force `question`, `direct`, `promise`, `recall`, `meta` or `aside` commits nobody.

The result says what the unit added to the state and what it removed from it: the suppositions that ended before the unit, the questions that it answers, the promises that it keeps, and the objections that it replies to. A commitment has the words `not accepted` if the profile does not accept its ground.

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

A list of the text has its last 30 items at most, and the structured content has each item. The tool reads the part of the reading that is current for the text, and it changes nothing in the workspace. A reading with a fault of its form has no state: call `report` for its findings.

## Rules for every tool

- A tool result has a text for the reader and structured content with the same data.
- When the input of a tool is not valid, the result is an error. The error text says how to correct the input.
- The server keeps its files in the workspace: the directory `.baroco/` where the server starts, or the directory in the environment variable `BAROCO_HOME`.
