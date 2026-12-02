# TODO: baroco

This list is the build plan for `docs/SPEC.md` (version 0.1). Section numbers such as §7.2 refer to that file.

## How to use this list

- One task is one commit, one version and one tag.
- Do the tasks in order. Each task leaves a product that builds, passes its tests and works end to end.
- Write the tests and fixtures of a task before its code (§6.7, §17.1).
- When a task is complete: set its box to `[x]`, add its version, change the version with `scripts/bump.sh`, run `scripts/ci.sh`, commit, tag.
- If a task shows that the plan is wrong, correct this list in the same commit.

Version rule. A task that adds or changes behaviour that a user can see increases the minor number. Each other task (tests, documents, tooling, corrections) increases the patch number. The major number stays 0 until the owner accepts milestone M6.

## Decisions

These decisions interpret the specification where it leaves a choice. The owner can reverse each one.

| # | Decision | Reason |
|---|---|---|
| D1 | The Lean library is `Baroco`, the executable is `baroco`, the Python package is `baroco-mcp`. The name `Prose` in §6.1, §6.7 and §11.5 means `Baroco`. | §20 item 10 gives the names. `Prose` is an older name. |
| D2 | A `baroco` subcommand reads one JSON request from standard input and writes one JSON response to standard output. It reads and writes no file. Exit code 0 means a result. Exit code 2 means a rejected request; the response then holds `error` with a code and a correction. Exceptions: `check` at T4 and `certify` start `lake env lean`. | A pure function is simple to test with golden files (§17.1). |
| D3 | `baroco-mcp` owns the workspace: handles, files, staleness, the call log, child processes. `baroco` computes each SHA-256 stamp, so a layer record is complete when it leaves the executable; Python compares stamps. A subcommand request is the tool input with each handle replaced by the stored content that the handle names. Python makes no decision about a check. | §6.1 and §17.1 give storage and staleness to Python. |
| D4 | Lean unit tests are in `BarocoTest/` and run with `lake test`. Golden tests run the built binary from `pytest`. | A test at build time does not run again when only a fixture changes. |
| D5 | On the checking path, the text of a block is a `List Char`. A word form is a `String`. A function on the checking path reads the characters of a form with `toList`, not with `String.all` or `String.any`. | Measured in the Lean 4.36.0 kernel: `String.toList` on 450 characters takes 6.8 s; lists of characters and short strings are fast. The kernel does not evaluate `String.all`. |
| D6 | Paragraph ids are stable across versions. `doc_open` gives `p01`, `p02`, ... in text order. `doc_revise` aligns old and new paragraphs: an unchanged or changed paragraph keeps its id, and a new paragraph gets the next unused id. | §8.1 requires obligation ids that do not change when other paragraphs change. §5 requires unchanged paragraphs to keep their layers. |
| D7 | Token offsets are byte offsets from the first byte of the block. Delimiters of emphasis and links are typed markup spans, and the text inside them is tokenized. Code, mathematics, citations, footnote references and HTML comments are opaque spans. | §7.1 requires each byte in exactly one token, whitespace run or typed span. |
| D8 | The segmenter is written in Lean and supports only the constructs of §7.1. Each other construct gives `SRC-UNSUPPORTED`. | §6.2 permits no other run-time dependency, so a Python Markdown parser is not available. |
| D9 | The wire schema id is `baroco/0.1`. It changes only when a released wire format changes. A format is released with the milestone that completes it; before that, a task can change it. A reader of a wire format requires an exact match. | The id names the format, not the release. No compatibility layer is kept. |
| D10 | `lakefile.toml` holds the version. `mcp/pyproject.toml` must agree, and a test checks this. `scripts/bump.sh` changes both, and `mcp/uv.lock`. | §6.7. |
| D11 | Lean: `autoImplicit` off, `linter.all`, warnings are errors, `lake lint`. The forbidden search of §6.7 also rejects `unsafe`, `implemented_by` and `extern`. A test inspects the compiled environment and rejects each axiom outside the permitted three. Python: `ruff` with all rules, `mypy --strict`, `pyright` strict, 100% branch coverage. | The owner asked for the strictest available tools. |
| D12 | Guide and protocol texts are compiled into the binary. A Lake `input_dir` target makes a text change start a rebuild. Lexicon and profile files are data in each request. | The owner edits lexicon files; a rebuild for each edit is not acceptable. |
| D13 | `SRC-NFC` uses the Unicode quick check. Its result has three values: in NFC, not in NFC, possibly not in NFC. | Lean core has no normalisation tables. P5 requires that unknown is not reported as a pass. |
| D14 | A rule that lists more than one layer in appendix A runs when the layers that it needs are present. Each other layer of the list refines the result. A rule with a words part or a words fallback needs only the words. Each response and each report names the refining layers that a rule ran without. | Appendix A lists such rules as `W, R` or `X; W fallback`. P12 requires a report of what did not run. |
| D15 | Work is on the branch `develop`. Nothing is pushed. | The owner reviews before `main` changes. |
| D16 | A word is compared with a word list by the key of its form: ASCII letters in lower case and, in a form of two characters or more, `'` for each apostrophe and `-` for each hyphen. A letter outside ASCII keeps its case. | §12.2 gives lower-cased keys and no more. A writer can type either apostrophe. Lean core has no Unicode case tables, and the lexicon is English. |
| D17 | The words part of `STY-W04` gives no hit when a punctuation mark, a form of `not` or a second form of `do` is between the form of `do` and `work`. A hit starts at the nearest form of `do`. | In `does not work`, the word `work` is the verb. Appendix A gives only "a form of `do`, at most three words, `work`"; without this limit, a common sentence is an error. Questions such as `does it work` stay hits until the syntax layer refines the rule. |
| D18 | The rules that read sentences count the words with a letter or a digit. A short sentence in `STY-S02` has at most 8 words, the limit that `STY-S03` gives for the answer. In `STY-S03`, the sentence after the question is not a question itself. A pattern of sentences is in one paragraph. The paragraph part of `STY-P03` gives one finding, at the ordinal of the first paragraph. The class `ordinal` also holds `finally` and `lastly`. | Appendix A leaves these points open. A finding points at words of one paragraph (§13). |
| D19 | A hit can have a severity of its own, for a rule with two reactions in appendix A. The budget of the rule does not count such a hit. A severity of the owner is the severity of each finding of the rule. In `STY-P01`, a sentence ends in an end mark; a paragraph of one short sentence gives one hit, a ban, and it is not also a short sentence. | Appendix A gives `warn; ban` for `STY-P01` and for four later rules. A title is not a sentence for effect. One setting for one rule is the simplest reading of §12.6. |
| D20 | A rule can give a finding about the document as a whole, with no place. `STY-C07` reads each sentence of the document that has a word, uses the standard deviation of the population, and compares squares by cross-multiplication. Its reason has no number, so the finding keeps its key when the text changes. | Appendix A gives the limit 0.35 and the number 12 only. Whole numbers keep the function total and exact for the kernel (P8). §13 has findings at the level of the document. |
| D21 | In `STY-C02`, two paragraphs share enough when the shared runs of 5 words are half or more of the distinct runs of each of them. The hit is the later paragraph. A repeated run of 12 words or more is a hit at its second place, and not in a paragraph that already has a hit of the first kind. | Appendix A says "share at least half of their word 5-grams". Half of the runs of the smaller paragraph only would make a short common phrase a copy; the repeated run catches a short paragraph inside a long one. |
| D22 | `STY-E02` gives a hit for each term of the column of the estimative scale that is not the column of the first term of the document. `STY-E03` gives one hit for a sentence: the words from the first term or level to the last. A term inside a longer term is not a term, and a certainty word inside a term of the scale is not a hit of `STY-E04`. | Appendix A names the fault and not the words; a finding points at words (P3). `almost certain` is a term of the scale and not a claim of certainty. |
| D23 | With no field `packs`, each pack runs. The choice of packs is for one call: the workspace does not keep it, and `report` runs each pack. Each pack has a rule from version 0.57.0 on (D43). A name that is not one of the five packs is rejected for its form. | §14 gives `packs?` to `doc_open` and to `style_check` and not to `report`, and says no more. P12 requires a statement of what did not run. |
| D24 | The segmenter reads ATX headings, list items, block quotations, footnote definitions, fenced code blocks and HTML comments, with the rules of CommonMark for the start and the end of a block. A table, an HTML block, a thematic break, a setext heading, display mathematics, an indented block and a link reference definition are `SRC-UNSUPPORTED`, a warning about the document. A code block or a comment with no end, and a comment with text after its end, are `SRC-UNSUPPORTED` too: CommonMark takes the lines to the end of the source, or the text after the comment, into the block, and a reader of the report must know that the checks did not read them. A block quotation is one block. Each block of text has an id `pNN`, and the marker of a block is markup. The evidence of `SRC-UNSUPPORTED` has no byte offset; the message has the byte range. | §7.1 names the constructs and leaves the rest to the builder (D8). A finding must keep its key when another part of the text changes, so that a decision about it stays (§13). |
| D25 | The inline scanner reads a part of the inline syntax of CommonMark and of pandoc with simple rules: no space inside the delimiters of emphasis, `_` not inside a word, no run of three delimiters, a link only with its destination in parentheses, mathematics with the rule of pandoc for `$`. A citation is a pair of brackets with `@key`, or `@key` alone. Markup that is not complete is plain text. A span can be inside another span, and two spans do not cross. | §7.1 names the kinds of span and D7 says which are opaque. The full rules of CommonMark for delimiter runs are long; `Cover.check` validates what the scanner finds. |
| D26 | A rule does not read a hit whose words are all quoted: between two double quotation marks of one paragraph, or in a block quotation. A mark with no partner quotes nothing, and a single quotation mark is no mark of a quotation. The rules of the pack `format` read quotations. | §12.4 exempts the inside of quotations "unless a rule says otherwise", and §12.5 gives a waiver for dashes in a quoted title, so `STY-F01` reads quotations. A single mark can be an apostrophe; a mark with no partner must not hide the rest of a paragraph. |
| D27 | A waiver in the source is an HTML comment on lines of its own. It is for the next block of text, and it takes the hits of its rule in this block out: they are no findings, and they do not count for a budget. A waiver gives no status to a finding. Each response names the waived blocks of a rule, and the report lists each waiver with its reason and with the number of hits that it leaves out. A comment that starts with `baroco:` and is no waiver in effect gives the finding `SRC-WAIVER` (warn): it has another form, it is inside a block of text, no rule has its id, or no block of text follows it. | §12.5 gives the form and the example of dashes in a quoted title. `STY-F01` has a budget: if a waiver only gave the status `waived` to findings, the dashes of the title would use the budget, and the dashes of the author would be findings. A comment inside a block of text does not say which block it is for, and a waiver for the wrong block hides findings, so it is no waiver. P11: no waiver and no failed waiver is silent. |
| D28 | A block starts with emphasis when a mark of emphasis or of strong emphasis starts at the first byte of its content, after its marker. `STY-F02` reads list items and strong emphasis; `STY-F04` reads paragraphs and both kinds. The hit is the words of the mark, and a mark with no word gives no hit. The layer `markdown` is present in each document, because the segmenter always runs. | Appendix A gives the two detections in one line each. The rule reads the first mark only, so emphasis around strong emphasis in a list item is no hit: the simple rule is easy to state and to check. |
| D29 | A code span, mathematics and a citation key with no brackets have no words, and each stands for a word of its sentence. The provisional split reads such a span as a stand-in: it can start a sentence after an end mark, and it has no word number. A citation in brackets, a footnote reference and a comment are no stand-ins: they follow the words that they belong to. | A sentence often starts with a key, as in `@smith2020 says ...`, or with a code span. The key is hidden, so the next word is in lower case, and without a stand-in the split joined such a sentence to the sentence before it. Each rule that reads sentences then read a wrong sentence. |
| D30 | For `STY-Q03`, a citation is for a quotation when the two are in one sentence. Between two sentences, a citation in brackets is of the sentence before it, and a key with no brackets is of the sentence after it. A citation has a locator if its text outside its keys has a digit, `§` or `¶`; a key with no brackets has its locator in brackets after it. A sentence with quoted words and with citations is a hit if none of the citations has a locator, and the hit is the quoted words of the sentence. | Appendix A says "a citation for a direct quotation with no page or section" and names no test. A locator of pandoc is a label and a number, so a digit is the simple sign of one; a locator with no digit is rare, and a waiver covers it. The rule reads quotations, because its hit is quoted words. |
| D31 | `SRC-NFC` is one finding about the document, at the first character that shows the fault: a character that NFC does not have, a combining character that is not in canonical order, or (result `maybe`) a character that can combine with the character before it. The tables of the quick check are a generated Lean module, made by `mcp/tests/unicode_tables.py` from the Unicode data of the pinned Python (Unicode 14.0), under the Unicode License V3. A test compares the module with the generator when the Python has this version of Unicode. | D13 gives the three results. One finding is enough, because the repair is to convert the whole text. Normalization is stable for each assigned character, so tables of an older version are right for each character that they know; the README states the limit for later characters. |
| D32 | The alignment of two versions does not read the order of the blocks. Each new block takes the first free old block with the same kind, text and markup: it is `unchanged`. Then each other new block, in text order, takes the free old block that is most like it: it is `changed`. Two blocks are alike when they share half or more of their distinct runs of two words, counted against the block with more runs; a block of one word is compared by its words, and a block with no word has no partner with another text. Each other new block is `new`, and each free old block is `removed`. | D6 gives the three results and no test. A block that moves keeps its layers. Runs of two words keep the id of a paragraph when about a quarter of its words change, and two paragraphs on different subjects do not share half of them. A wrong partner costs little: the layers of a changed block are stale in each case. |
| D33 | The next version of a document takes the findings log of the version before it, so a finding of the two versions keeps its id and its decision. The quoted words of a finding are in its key. A finding with the decision `fixed` that is still in the new text is open again: `doc_revise` appends this decision to the log. `doc_revise` also gives the findings of the rules that need only the words and the Markdown structure, as `doc_open` does. | §6.5 puts `findings.jsonl` in the directory of a version, and §13 says that a disposition is an appended record. With a log for each version and nothing more, each revision loses each waiver. A decision `fixed` about a finding that the text still has is wrong, and a wrong decision must not hide a finding. |
| D34 | The closed list of relation subtypes is the 16 subtypes that the documentation of Universal Dependencies has for English (version 2, read on 2026-12-03): `acl:relcl`, `advcl:relcl`, `aux:pass`, `cc:preconj`, `compound:prt`, `csubj:outer`, `csubj:pass`, `det:predet`, `flat:foreign`, `nmod:desc`, `nmod:poss`, `nmod:unmarked`, `nsubj:outer`, `nsubj:pass`, `obl:agent`, `obl:unmarked`. An earlier name such as `obl:tmod` is a subtype that is not in the list: it is read as its universal relation, with a note. The features of a word are pairs of a name and a value, with no closed list. | §7.3 names six subtypes "and the rest of the closed list", and says that an unknown subtype maps to its base relation with a note. The list of features of Universal Dependencies grows with each version, and the checks read a few features by name. |
| D35 | The checks of an annotation that give warnings and notes read the conditions of §7.3 in this way. `SYN-FEAT`: a word with the tag `VERB` or `AUX` has the feature `VerbForm`; a finite word with the tag `VERB` has the feature `Tense`, but not in the imperative mood; no auxiliary must have a tense. `SYN-PUNCT`: a punctuation mark can be the head of a punctuation mark, and of no other word. `SYN-ESCAPE`: the share of 2 in 100 is that of the words of one paragraph, and the finding is at the first word with the tag `X` or the relation `dep`. `SYN-NONPROJ`: a word has a crossing arc if a word between it and its head is not below that head. `SYN-LONG`: the count is the word count of a text, where a punctuation mark is no word. | In Universal Dependencies for English, an imperative and a modal auxiliary such as "can" have no tense, so the literal condition gives a warning about a correct row. A rule such as `STY-S09` asks if a sentence has a finite verb, and the finite verb is frequently an auxiliary. The validator of Universal Dependencies permits a punctuation mark below a punctuation mark, and a sentence of marks only can have no other tree. The annotation of one paragraph is the unit of `syntax_put`, so a check of the validation cannot count the words of the document. The definition of a crossing arc is the usual one. The word counts of the tool leave out the punctuation marks. |
| D36 | `syntax_put` takes the annotation of one paragraph by one reader. A fault of the form of the CoNLL-U text is a rejection with the code `bad-conllu`, which names each line. An annotation with an error of a check `SYN-*` is not stored: the result has `accepted: false`, and its findings have no id, because they are not findings about a layer of the document. The warnings and the notes of an accepted annotation are findings of the log. The stored file `syntax/<reader>/pNN.conllu` is the text of the annotation, with line ends as line feeds, and it has no stamp. A stored annotation is `current` if it is a correct annotation of the words of its paragraph, and `stale` if it is not. Each call that reads an annotation validates it again. A new version of a document takes the annotations of the paragraphs that it keeps. Only the last version of a document takes a new annotation. A paragraph with no word has no annotation: a request for it is rejected with the code `no-words`. | §6.5 says that each layer file records the SHA-256 of the text of its paragraph. An annotation repeats each word of its paragraph (P1), so the comparison of its forms with the words says exactly what a stamp says, and a file that a person can edit needs no trust. A change of the markup of a paragraph that keeps its words then keeps the annotation, and an annotation is the most expensive layer to make (§19, risk 1). The findings log only grows, so the errors of each attempt of a reader would stay in it. An annotation of a version that is not the last one would not go to the next version, so the work would be lost without a message. |
| D37 | `SYN-ROOT` also gives an error for a row with the head 0 and a relation that is not `root`, and for a row with the relation `root` and a head that is not 0. The same holds for an alternative. A label that is no relation gives only its finding of `SYN-LABEL`. | §7.3 says that each sentence has exactly one root. Universal Dependencies has the relation `root` for the word with the head 0 and for no other word. The views of an annotation read the tree for some questions and the labels for others, so the two must agree: a root with another label is a clause head for one rule and not for another. |
| D38 | The views of an annotation read §7.3 in this way. The head of a clause is a verb (tag `VERB` or `AUX`) or a word with a copula that is the root of its sentence, or that has one of the relations `ccomp`, `xcomp`, `advcl`, `acl`, `csubj` and `parataxis` (or a subtype), or that is a conjunct of the head of a clause. The subject of a clause is its dependent with the relation `nsubj` or `csubj` (or a subtype); a clause with no such dependent shares a subject: a conjunct has the subject of the clause before it, and an open complement has the object of its governor, or the subject of the governor if that has no object. A noun phrase is its head and the subtree of each dependent with the relation `det`, `amod`, `nummod`, `clf`, `compound`, `flat` or `nmod` (or a subtype): a clause on the noun, a conjunct, an apposition and the case marker of the noun are outside. A clause is passive if its head has a dependent `nsubj:pass`, `csubj:pass` or `aux:pass`. | §7.3 says that a clause head is a verb or copular predicate that is a root, or is attached by one of seven relations to a clause head. Read word for word, a relative clause on a subject is no clause, because its noun is no clause head. The first six relations are relations of clauses in Universal Dependencies, and only `conj` joins words of each kind, so only a conjunct needs a clause head as its head. The basic dependencies do not repeat a shared subject, and the rules ask who does the action of each clause. The rules that quote a noun phrase need a span that a reader can take in: a phrase with its relative clauses can be most of a sentence. |
| D39 | For the style rules, a paragraph has one annotation in force at most: the current annotation of the reader whose name is first in the order of the names. The sentences of such a paragraph are the sentences of the annotation. A rule has the list of the refining layers that this build reads (`built`). A finding rests on an annotation if the rule does not give its hit for the document without the annotations: such a finding names the reader of the annotation in force for its paragraph in `readers`, and such a finding about the document as a whole names each reader with an annotation in force. Each other finding names no reader. A rule that the syntax layer refines ran without the layer if this build does not read the layer for the rule, or if a paragraph with a word has no annotation in force. The warnings and the notes of each current annotation, of each reader, are current findings of the document. | §7 and §12.1 speak of the syntax layer as one layer, and §6.5 keeps an annotation for each reader. With the annotations of two readers for one paragraph, the rules must read one of them, or give each finding twice. One annotation in force keeps one set of current findings for a version, so the findings log, the budgets and the report stay as they are. The order of the names is a rule that the owner can see and control. A second reader, such as a parser, is for the comparison of readers (`diff`, M3). The key of a finding has its readers (P4). A finding that needs no annotation names no reader, so it keeps its id and its decision when a reader gives an annotation; a finding that rests on an annotation does not keep a decision when another reader comes into force. |
| D40 | In a paragraph with an annotation in force, the lexical detector matches a member of a class in three ways: by the key of the form of a word, as before; by the key of the lemma of its row; and, for a member `lemma/UPOS`, by the lemma and the part of speech. The rule does not give a hit by the lemma without the annotation, so its finding names the reader (D39); a hit by the form names no reader. A word whose form or lemma has the register `technical` is exempt where the rule exempts terms. The other detectors that read a class, for closed lists such as the forms of `do`, compare forms only. A response counts the members with a part of speech as not applied if a paragraph with a word has no annotation in force. | §12.2 says that the keys are forms, lemmas, or `lemma/UPOS`. A lemma comes from a reader, so a hit that needs it rests on the reading, and the triage must be able to blame the reading (P10). A hit by the form does not change when a reader gives an annotation, so its finding keeps its id and its decision. |
| D41 | The rules that read the tree read appendix A in this way. `STY-W04`: in a paragraph with an annotation in force, a hit of the words is a hit only if `work` is below the form of `do` in the tree, so that `do` is no auxiliary of the verb `work`, and if the clause has a subject that is no person; a clause with no subject is no hit. A person is a proper noun, or a word whose form or lemma is in the new class `person` of the lexicon; the subject of a relative clause stands for the noun of the clause. `STY-W06`: a verb whose lemma is in the new class `copula-verb` (`mark`, `represent`) with a noun as its object is a hit, if its subject is no person. `STY-W09`: an adverb in `-ly` is a word with the tag `ADV` whose form ends in `-ly`, and the new class `plain-ly` holds the adverbs that do not count, such as `only`. A budget of a rule that needs the syntax layer counts the words of the paragraphs with an annotation in force. | Appendix A says "only when the subject is not a person" and "with a predicate noun phrase", and the annotation has no mark for a person or for a predicate. A list of words for people is data that the owner can change. In `she represents the union`, the verb does not stand for a form of `be`, and the subject is the simplest test for that. The word `only` is the most frequent adverb in `-ly`, and it is not an adverb of manner. A rule that reads only some paragraphs must not count the words of the others. |
| D42 | `STY-S05`: a triad is a word with exactly two conjuncts, where the three words have one part of speech. The budget of the rule (1 for each 300 words) counts the triads; a semicolon chain is a finding in each case. `STY-S07`: the clause is at the end of its sentence if its last word is the last word of the sentence that is no punctuation mark, and it is after a comma if a comma is directly before its first such word. The object counts if a word of its noun phrase is in the class `vague` or `significance`. `STY-S09`: a full sentence is a sentence with a word that has the feature `VerbForm=Fin`. A sentence with a verb or an auxiliary that has no feature `VerbForm` is no fragment for the rule. The sentence before is a sentence of the same paragraph. | Appendix A gives each of these conditions in a few words. A verb with no feature can be finite, and `SYN-FEAT` gives a warning for it, so the rule must not call its sentence a fragment. An object such as `a pivotal moment` has the inflated word as a modifier, and an object such as `its role` has it as the head. |
| D43 | A budget can count clauses: `{"limit": 1, "per": 10, "unit": "clauses"}`. The count is of the clause heads of the paragraphs with an annotation in force, and the number of permitted hits is rounded up, as for words. The unit `words` is the unit with no field; a response names only the unit `clauses`. The owner can give each rule a budget of each unit. `STY-S10`: a passive clause is a clause head with a dependent `nsubj:pass`, `csubj:pass` or `aux:pass` (D38); a participle with no such dependent is no passive clause for the rule. The hit is the passive auxiliaries and the verb. `STY-S11`: the subject is the subject among the dependents of the clause head, and it is a `NOUN` whose form or lemma is in the new class `nominal`. A copula is a `cop` dependent, or a form of the class `be` that is the clause head (`the decision is that we go`, `there was an investigation`). `STY-S13`: the main subject is the subject of the root of the sentence; it starts at the first word of its subtree; the count is the word count of the text before it in the sentence. The pack `clarity` now has rules, so no build has a pack with no rule: the line about such a pack is removed. | Appendix A gives `more than 1 clause in 10` for `STY-S10`, which is a rate for clauses and not for words. The class `nominal` is in §12.3 of the specification, with no members. A budget of one more kind is less than a second mechanism for rates. |
| D44 | `STY-S14`: a parenthetical is a word with the relation `parataxis` or `appos` (or a subtype); a relative clause is a word with the relation `acl:relcl`; the two are in one sentence of 35 words or more, and the hit is the sentence. Brackets and dashes in the text are not read: the annotation says what an aside is. `STY-S15`: a noun is a word with the part of speech `NOUN` (a proper noun is none), and the nouns of a stack are next to each other in one sentence. A declared term is a word with the register `technical` (§10.1): such a noun is in no stack and ends a row of nouns. A term of more than one word has no entry in the lexicon. `STY-S16`: a dash is a word of the characters `-`, `–` and `—` only. A clause is on one side of the mark if its head and its own subject are on that side. The mark is a hit only if its head in the tree is the head of a clause on one side, and a clause is on the other side: so the colon of `10:30` and the dash of `3–5` are no hits. The hit is the mark; the rule is a ban, and a hit for a colon is a warning. | Appendix A names `a parenthetical`, `a declared term` and `a complete clause` and does not define them. A relation of the annotation is a decision of the reader that the report can show; a guess from brackets would count one aside two times when a relative clause is in brackets. A mark that is attached inside a phrase delimits no clause. |
| D45 | `STY-S17`: `it is X that` is a predicate with a copula, a dependent `it`, and a dependent clause after the predicate that starts with `that`. With `it` as an expletive, each such clause counts (`it is clear that the plan failed`). With `it` as a subject, only a relative clause counts, so `it is so simple that we can go` is no hit. `what ... is` is a clause that starts with `what` as the subject of a copula; a question such as `what is the plan?` has no clause as its subject. The copula is a `cop` dependent or a form of the class `be` that is the head of its clause. `STY-S18`: the readings of `House.lean` of StoryLangLib, in relations of Universal Dependencies: the head of the clause is a `VERB` with the relation `acl:relcl`; the relations that extend a clause are `obj`, `iobj`, `ccomp`, `xcomp`, `obl`, `advcl`, `advmod`, `nmod`, `csubj` and `dep`; a clause after a comma or an opening bracket is not restrictive; clefts and sentences with an expletive are exempt. `STY-P02`: `abstract` is the kind of a chain (§7.4), and a chain is a part of a reading. So this build gives the part with the class `significance`, on the sentences of an annotation, and names `reading` as a layer that refines the rule. The part with an abstract subject is in task M4.19. | Appendix A gives `it is X that`, `what ... is` and `nothing after its subject and the gap` in a few words, and gives the layer X for `STY-P02`. The source of the three rules is `House.lean`: emphatic clefts, deferred assertion, bare relative clauses and slop emphasis. |

## Owner actions

The builder cannot do these. They do not block the build.

- [ ] Set the thresholds of §17.3 (the proposals are in use until then).
- [ ] Write the background lists of the three profiles (§20 item 7).
- [ ] Edit `lexicon/house.json`: severities, budgets, additions (§20 item 6).
- [ ] M1: run three drafts through `doc_open` and `report`; measure the precision of lexical rules (§18).
- [ ] M2: mark style hits on 10 documents (§17.3).
- [ ] M3, M4, M5: run the evaluation sets E3, E4 and E2 with model readers and record the rates (§17.2).
- [ ] Check the names on Reservoir and PyPI before publication (§20 item 10).

## M0 Skeleton

Accept (§18): `lake build` and `lake test` pass; a client lists the tools.

Complete at v0.4.2. A test starts the server on stdio, and a client lists the tools. The workflow file has not yet run on GitHub, because nothing is pushed.

- [x] **M0.1** (v0.1.0) Lean package. `lean-toolchain` (4.36.0), `lakefile.toml` with the options of D11, library `Baroco`, executable `baroco`, test library `BarocoTest` as the test driver, `Baroco/Version.lean` (version read from `lakefile.toml`), `baroco --version`, `scripts/bump.sh`. Accept: `lake build`, `lake test` and `lake lint` pass with no warning.
- [x] **M0.2** (v0.1.1) Forbidden search. `scripts/forbidden.sh` rejects `sorry`, `axiom`, `native_decide`, `partial def`, `unsafe`, `implemented_by`, `extern` under `Baroco/` outside `Wire/`, and in no case `sorry`. Fixtures show three rejected files and three accepted files.
- [x] **M0.3** (v0.1.2) Check script. `scripts/ci.sh` runs every check that exists: the forbidden search, the build, the tests, the linters. Each later task adds its checks to this script.
- [x] **M0.4** (v0.1.3) Environment audit. `BarocoTest/Audit.lean` reads the compiled environment and fails when a declaration of `Baroco` outside `Baroco.Wire` uses an axiom outside `propext`, `Classical.choice`, `Quot.sound`, or is partial, unsafe, opaque, `implemented_by`, `extern`, or defined by well-founded recursion or a partial fixpoint.
- [x] **M0.5** (v0.2.0) CLI protocol. `Baroco/Wire/Envelope.lean`: schema id, request and response envelope, error codes. `Main.lean`: subcommand table, standard input to standard output, exit codes of D2, `--help`. Unit tests on the pure dispatch function.
- [x] **M0.6** (v0.3.0) `guide` subcommand. Topic texts in `kit/`, compiled in (D12). No topic: the topic list and the recommended first call. Unknown topic: an error that lists the topics.
- [x] **M0.7** (v0.3.1) Python project. `mcp/pyproject.toml` with `uv`, MCP SDK 2.x, the tools of D11, `baroco_mcp` package, version agreement test (D10), `uv.lock`. Python 3.11 is the test version, because it is the oldest supported version.
- [x] **M0.8** (v0.3.2) JSON Schema files in `schema/`: common definitions, error, `guide`, L0 blocks, L1 words (§7.1, §7.2). A test validates each schema file and its valid and invalid examples.
- [x] **M0.9** (v0.3.3) `procs.py`. Run a child in its own process group with a timeout; kill the group on timeout or cancellation (§6.6). Tests use stub binaries.
- [x] **M0.10** (v0.3.4) `store.py`, first part. Workspace root (`.baroco/` or `BAROCO_HOME`), `log/calls.jsonl` with duration (§14).
- [x] **M0.11** (v0.4.0) `server.py`. MCP server on stdio with the `guide` tool, fixed tool order, structured content and text summary, tool errors with corrections, `server/discover`. A test confirms `resultType`, `ttlMs` and `cacheScope` (§6.3).
- [x] **M0.12** (v0.4.1) Golden test runner. `pytest` runs each `fixtures/golden/<subcommand>/<case>` through the binary and validates requests and responses against `schema/`.
- [x] **M0.13** (v0.4.2) CI and documents. `.github/workflows/ci.yml` calls `scripts/ci.sh` on Linux and macOS, with Python 3.11 and 3.14; `README.md` explains build, test and MCP registration; `LICENSES/` holds the StoryLangLib MIT notice.

## M1 Words and lexical style (T0)

Accept (§18): the tokenizer round-trip theorem is proved; the worked example produces a report.

### Words, end to end

- [x] **M1.1** (v0.4.3) Character classes (`Source/Bytes.lean`): whitespace, symbol ranges, word characters, UTF-8 byte length of a character list.
- [x] **M1.2** (v0.4.4) Tokenizer (`Source/Token.lean`, §7.2 rules 1 to 3): pieces of a character list by a local boundary rule; tokens with byte offsets. Total, structural recursion. Two firing and two non-firing tests for each rule.
- [x] **M1.3** (v0.4.5) Round-trip theorem: the pieces of a text, joined, are the text. Offset theorem: each token starts at the byte length of the pieces before it.
- [x] **M1.4** (v0.4.6) Words (§7.2 rule 4): the closed clitic list, `cannot`, hyphenated compounds stay whole, byte range of each word.
- [x] **M1.5** (v0.4.7) Blocks, first part (`Source/Block.lean`): lines, blank lines, paragraphs with byte ranges, ids `p01`...
- [x] **M1.6** (v0.4.8) SHA-256 (`Wire/Sha256.lean`), for the stamps of layer records (D3). The tests compare it with the reference implementation in Python.
- [x] **M1.7** (v0.4.9) Wire formats for blocks and words (`Wire/Decode.lean`, `Wire/Blocks.lean`, `Wire/Words.lean`): strict decoders with messages that name the place of a fault; the blocks record with its decoder, which cuts the source again and takes only the ids from the record; the words record and the compact table. The words record has no decoder: the words are a function of the source.
- [x] **M1.8** (v0.5.0) `doc_open` subcommand, first part: text to blocks and word tables with word counts. Golden tests include appendix C (34 words with the listed ids).
- [x] **M1.9** (v0.5.1) `store.py`, documents: document id, handle `<doc-id>@v<nnn>`, `meta.json`, `source.md`, `blocks.json`, `pNN.words.json` with the stamps that `baroco` computed (§6.5).
- [x] **M1.10** (v0.6.0) `doc_open` tool. The response of a subcommand has the field `records` for the workspace: the server stores each record under its name and returns the rest. `guide` recommends `doc_open` as the first call.
- [x] **M1.11** (v0.7.0) `words` subcommand and tool: the word tables of the paragraphs that the caller names, as compact text.

### Findings, end to end

- [x] **M1.12** (v0.7.1) Findings (`Report/Finding.lean`, `Wire/Finding.lean`, §13): record, severity, blame, status, quote cut from source bytes (P3), stable key.
- [x] **M1.13** (v0.7.2) Lexicon, first part (`Lexicon/Lex.lean`, `Wire/Lexicon.lean`, §12.2): classes of single forms, merge of base, house and local, `lexicon/base.json` with the first classes.
- [x] **M1.14** (v0.7.3) Rule model (`Style/Rule.lean`, §12.1) and the shared lexical detector (`Style/Lexical.lean`); rule `STY-W02` in `Style/Pack/Tropes.lean`; findings of rules in text order; Lean tests with three firing and three non-firing cases.
- [x] **M1.15** (v0.8.0) `style_check` subcommand and tool; `doc_open` returns T0 findings; rules not run are listed with the missing layer (P12). Fixture format `fixtures/rules/<id>.json`; a test requires three firing and three non-firing cases for each rule of the executable.
- [x] **M1.16** (v0.9.0) Findings store: `findings.jsonl` (append-only), finding ids, `finding_set` subcommand and tool, dispositions as appended records (§13, §9.5).
- [x] **M1.17** (v0.10.0) `report` subcommand and tool (`Report/Render.lean`): Markdown in text order and JSON; the closing section of §13; limit of 30 findings in other tools (§14).

### Sentences and the lexicon

- [x] **M1.18** (v0.10.1) Provisional sentences (`Source/Sentence.lean`): terminal punctuation, class `abbreviation`, closing quotation marks and brackets.
- [x] **M1.19** (v0.11.0) Lexicon, entry kinds: a member of a class is a form, a list of forms (a multiword entry) or `lemma/UPOS`. The lexical detector matches multiword entries. An entry with a part of speech does not apply without L2, and each response counts these entries.
- [x] **M1.20** (v0.12.0) Lexicon, `register` and `drop`: the register of a word (`technical`, `proper`, `rare`, `plain`); a later document removes a class from a word only with `drop`, and every report lists the drops (P11).
- [x] **M1.21** (v0.13.0) Base lexicon: port the closed classes of StoryLangLib `base-lexicon.json`; add the classes that appendix A names.
- [x] **M1.22** (v0.14.0) Rule settings and budgets: severities, budgets and the switch `off` for a rule in `house.json`; a budget is a count for each document or a ratio by cross-multiplication; `STY-W08`, `STY-F01`.

### Lexical rules of appendix A

- [x] **M1.23** (v0.15.0) Word-class rules: `STY-W01`, `STY-W03`, `STY-W05`, `STY-W07`; local exemption of a technical use.
- [x] **M1.24** (v0.16.0) Phrase-class rules: `STY-S06`, `STY-T01` to `STY-T04`, `STY-T09`, `STY-T10`, `STY-C01`.
- [x] **M1.25** (v0.17.0) Form keys (D16): the lexical detector, the registers and the abbreviation list compare a word by the key of its form, so a member with a clitic matches a text with either apostrophe; a lexicon document writes each form as its key.
- [x] **M1.26** (v0.17.1) Hits in text order: the hits of a rule are put in text order before its budget applies, so a rule that reads more than one class counts its hits as the text has them.
- [x] **M1.27** (v0.18.0) Pattern rules on words: `STY-W04` (words part, D17), `STY-W06` (words fallback), `STY-T05` (words part), `STY-T06` (words part). A rule names the layers that refine it, and each response names those that are absent (D14).
- [x] **M1.28** (v0.18.1) Schema examples from golden cases: the requests and responses of the golden cases are the examples of the formats of the subcommands; an invalid response is a golden response with one change, made in the test; each subcommand rejects an unknown field. The stored examples of these formats go, and `finding_set.request` does not require `log` any more, as the executable reads it.
- [x] **M1.29** (v0.19.0) Quotes in finding lines: the message of a style finding names the rule and the reason and does not repeat the words; a line of text shows the quoted words after the place, and a quote of more than 12 words in a short form (§13 keeps `quote` and `message` apart).
- [x] **M1.30** (v0.19.1) Provisional sentences, runs of end marks: end marks that follow each other, as in `?!`, end one sentence, and a word in lower case after them continues it.
- [x] **M1.31** (v0.19.2) Provisional sentences, straight quotation marks: after an end mark, the mark `"` stays with the sentence only if the sentence has an open quotation; if not, it opens the next sentence.
- [x] **M1.32** (v0.20.0) Sentence rules (D18): `STY-S02`, `STY-S03` (words part), `STY-S04`, `STY-S05` (semicolons), `STY-P03`. They read the provisional sentences, so the syntax layer refines them.
- [x] **M1.33** (v0.21.0) `STY-P01`, short sentences for effect: a rule with two reactions (D19). A hit can have a severity of its own, and the budget of the rule does not count such a hit.
- [x] **M1.34** (v0.21.1) A merge sort that the kernel evaluates (`Sort.lean`): structural recursion with fuel, stable, with the theorem that the sort only moves items. It replaces the insertion sort of hits and findings, and `STY-C02` needs it to compare runs of words.
- [x] **M1.35** (v0.22.0) `STY-F03`, decorative characters: each word with a character of the class `decor`.
- [x] **M1.36** (v0.23.0) Findings about the document as a whole (D20); `STY-C07`, flat rhythm, by cross-multiplication.
- [x] **M1.37** (v0.24.0) `STY-C02`, duplicated text (D21): paragraphs that share half of their runs of 5 words; a repeated run of 12 words or more.
- [x] **M1.38** (v0.25.0) Estimative rules (D22), in the pack `estimative`: `STY-E01` and `STY-E04` (words part), `STY-E02`, `STY-E03`.
- [x] **M1.39** (v0.26.0) Packs (`Style/Pack/*.lean`, §12.6, D23): `tropes`, `clarity`, `format`, `estimative`, `scholarly`; the `packs` argument of `doc_open` and of `style_check`.
- [x] **M1.40** (v0.27.0) `style_check` with `paras` (§14): the response lists the findings of the named paragraphs only; the rules read the whole document, and the log gets each new finding.

### Markdown

- [x] **M1.41** (v0.27.1) Lines of Markdown (`Source/Line.lean`): what each line is or starts, by its first characters: a heading, a list item, a block quotation, a footnote definition, a code fence, an HTML comment, or a construct that the segmenter does not read. The kernel evaluates the function.
- [x] **M1.42** (v0.27.2) Audit, helpers of private types: the environment audit takes the helpers that Lean generates for a private inductive type and for its constructors as generated, and still reads each private declaration of an author.
- [x] **M1.43** (v0.28.0) Blocks, second part (D24): headings, list items, block quotations, footnote definitions, code blocks, HTML comments; `SRC-UNSUPPORTED` with a byte range for each other construct (§7.1). The marker of a block is a typed span, and the tokenizer does not read it.
- [x] **M1.44** (v0.29.0) Inline spans (D7, D25): emphasis, strong emphasis, code, link, citation, footnote reference, inline mathematics, HTML comment. The tokenizer reads the text of emphasis and of a link and no other byte of a span.
- [x] **M1.45** (v0.30.0) `Cover.check` (`Source/Cover.lean`): the partition of the source into blocks and of each block of text into tokens, markup and whitespace; the words of each token; the shape of each typed span; no crossing spans. A wrong segmentation gives the finding `SRC-COVER`.
- [x] **M1.46** (v0.31.0) Exemptions (§12.4, D26): rules skip code, mathematics and quotations unless the rule says otherwise. Code and mathematics have no words; a hit inside a quotation or a block quotation is no hit.
- [x] **M1.47** (v0.32.0) Waivers in the source (§12.5, D27): `<!-- baroco: allow <rule-id> because <reason> -->` before a block takes the hits of the rule in the block out; each response names the waived blocks; every report lists the waivers; `SRC-WAIVER` for a comment that waives nothing.
- [x] **M1.48** (v0.33.0) Blocks with no end (D24): a code block that no fence closes, an HTML comment that no `-->` closes, and an HTML comment with text after its end are constructs that the segmenter does not read, so each gives `SRC-UNSUPPORTED`.
- [x] **M1.49** (v0.34.0) `STY-F02` and `STY-F04` (D28): the layer `markdown` is present; a rule reads the emphasis at the start of a list item or of a paragraph.
- [x] **M1.50** (v0.35.0) `STY-F05`: headings. A rule can be off by default, and a setting of the owner turns it on.
- [x] **M1.51** (v0.36.0) Sentences after a span with no words (D29): a code span, mathematics or a citation key with no brackets stands for a word, so it can start a sentence after an end mark.
- [x] **M1.52** (v0.37.0) `STY-Q03` (pack `scholarly`, D30): a citation for a direct quotation with no page or section.
- [x] **M1.53** (v0.38.0) `SRC-NFC` (D13, D31): quick-check tables made by a script from the Unicode data of Python; three-valued result.

### Versions and the lexicon tool

- [x] **M1.54** (v0.39.0) The record of layer L0 holds `last_id`: the highest paragraph id that a version of the document used, so that a later version does not use an id again (D6).
- [x] **M1.55** (v0.39.1) Alignment of two versions (D6, D32): a block of the new text is `unchanged`, `changed` or `new`, and a block of the old text that has no partner is `removed`.
- [x] **M1.56** (v0.40.0) The key of a finding has its quoted words, so that a decision does not go to other words at the same place of a later version.
- [x] **M1.57** (v0.41.0) Subcommand `doc_revise`: the next version of a document from a new text, with the status of each paragraph, the layer records and the findings; the new version takes the findings log of the old version (D33).
- [x] **M1.58** (v0.42.0) Tool `doc_revise`: the server stores the new version. Only the last version of a document can be revised.
- [x] **M1.59** (v0.43.0) `doc_status`: the state of the layer records of each paragraph (`current`, `stale`, `absent`), the findings of tier T0 with the open ones, and the suggested next call. Layers of readers come with M2.
- [x] **M1.60** (v0.43.1) `lexicon/common-words.txt`: a list under an open licence, with the licence recorded.
- [x] **M1.61** (v0.44.0) `lexicon` subcommand and tool, operation `get`: the classes, the registers and the drops of the merged lexicon, or the members of one class (§12.2).
- [x] **M1.62** (v0.45.0) `lexicon`, operation `audit`: the words of a document that are not in the list of common words and have no register (§10.1, §12.3).
- [x] **M1.63** (v0.46.0) `lexicon`, operation `put`: decisions about words in `.baroco/lexicon/local.json`, with the reader that decided (§10.1).
- [x] **M1.64** (v0.47.0) The report names the words of the document with a register, and who decided each one (§10.1).
- [x] **M1.65** (v0.47.1) Performance and acceptance (`mcp/tests/test_acceptance.py`): `doc_open` at T0 on 5,000 words in under 2 seconds (measured: 0.45 seconds through the tool); the worked example gives a report; one session uses each M1 tool; `README.md` and `kit/usage.md` describe every M1 tool. The reports of three drafts of the owner and the precision of the lexical rules are owner actions.

## M2 Syntax and structural style (T1)

Accept (§18): fixtures pass; `SYN-*` checks reject ten malformed files with the right word id.

- [x] **M2.1** (v0.47.2) `Syntax/UD.lean` (D34): the 17 UPOS tags, the 37 universal relations, the closed English subtypes, features. An unknown subtype maps to its base relation with a note.
- [x] **M2.2** (v0.47.3) `Wire/Conllu.lean`: CoNLL-U text to raw rows: ten columns, comments, sentences, range lines, `Alt=<head>:<relation>:<live|remote>` in MISC. Errors name the line.
- [x] **M2.3** (v0.47.4) `Syntax/Row.lean`: typed rows; sentence-local ids to paragraph word ids.
- [x] **M2.4** (v0.47.5) `Syntax/Edit.lean`: the edit report for the forms of the rows against the words of the paragraph (port of the token diff, total and structural).
- [x] **M2.5** (v0.47.6) `Syntax/Wf.lean`, errors: `SYN-ECHO` and `SYN-COVER` from the edit report, `SYN-ROOT`, `SYN-CYCLE`, `SYN-LABEL`.
- [x] **M2.6** (v0.47.7) `Syntax/Wf.lean`, warnings and notes: `SYN-FEAT`, `SYN-PUNCT`, `SYN-ESCAPE`, `SYN-NONPROJ`, `SYN-LONG`.
- [x] **M2.7** (v0.48.0) Subcommand `syntax_put` (D36): the validation of the annotation of one paragraph by one reader. An annotation with an error is rejected, and its findings have no id. The warnings and the notes of an accepted annotation are findings of the log. A fault of the form of the CoNLL-U text is a rejection that names each line.
- [x] **M2.8** (v0.48.1) Ten malformed files in `fixtures/syntax/malformed`, each with the expected check and word numbers: `syntax_put` rejects each.
- [x] **M2.9** (v0.49.0) Tool `syntax_put`: storage in `syntax/<reader>/pNN.conllu` (D36), only for the last version; the same content twice changes nothing.
- [x] **M2.10** (v0.50.0) `doc_revise` carries the annotations of the paragraphs that the next version keeps, and names the annotations that are stale: those that are not correct annotations of the new words.
- [x] **M2.11** (v0.51.0) `doc_status`: the state of the annotation of each paragraph for each reader, and the call to make next.
- [x] **M2.12** (v0.52.0) `SYN-ROOT`: the head 0 and the relation `root` go together (D37).
- [x] **M2.13** (v0.52.1) `Syntax/View.lean`: children, yield, clause heads, subject of a clause, noun-phrase spans, passive clauses.
- [x] **M2.14** (v0.52.2) `Style/Rule.lean` (D39): a paragraph of a document can have the typed rows of the annotation in force and the name of its reader; the sentences of such a paragraph are those of the annotation; a finding of a rule that reads the syntax layer names the reader.
- [x] **M2.15** (v0.53.0) `style_check`, `report`, `doc_status` and `doc_revise` read the annotations of the version (field `syntax`): the rules read the annotation in force for each paragraph, the warnings and the notes of each current annotation are current findings of tier T1, and a result says which rules ran without the layer and for which paragraphs.
- [x] **M2.16** (v0.54.0) The keys of the lexicon with a syntax annotation (D40): a member matches a word by the lemma of its row, and a member `lemma/UPOS` matches by the lemma and the part of speech. A finding of such a hit names the reader.
- [x] **M2.17** (v0.55.0) Rules: `STY-W04` (subject is not a person), `STY-W06` (`mark`, `represent` with a predicate noun phrase), `STY-W09`.
- [x] **M2.18** (v0.56.0) Rules: `STY-S05` (triads), `STY-S07`, `STY-S09`.
- [x] **M2.19** (v0.57.0) Rules: `STY-S10`, `STY-S11`, `STY-S13`.
- [x] **M2.20** (v0.58.0) Rules: `STY-S14`, `STY-S15`, `STY-S16`.
- [x] **M2.21** (v0.59.0) Rules: `STY-S17`, `STY-S18`, `STY-P02`.
- [ ] **M2.22** Rules: `STY-T06` (syntax part), `STY-T07`.
- [ ] **M2.23** Hits that depend on an `Alt` analysis carry `analysis-dependent` (§12.1).
- [ ] **M2.24** Lexicon audit with lemmas: verbs with no decision on `animate`; nouns that look like nominalisations with no decision on `nominal` (§12.3).
- [ ] **M2.25** `report` and the documents cover L2; the acceptance test of the milestone.

## M3 Uptake (T2)

Accept (§18): the M3 threshold; a blind reader started from the kit completes a 1,000-word document without seeing any file.

- [ ] **M3.1** `lexicon/triggers.json` (appendix B) and `Lexicon/Trigger.lean`: trigger forms for each kind, multiword triggers, `narrow` forms.
- [ ] **M3.2** `Oblig/Kind.lean`: the obligation record, the kinds, the answer type and the closed `na` reasons of each kind.
- [ ] **M3.3** `Oblig/Gen.lean`: `UNIT`, `QUEST`, `REF`.
- [ ] **M3.4** `Oblig/Gen.lean`: `CONN`, `ATTR`, `STANCE`, `PROM`, `BACK`; count of `narrow` forms that raised nothing (P2).
- [ ] **M3.5** Obligations with L2: `UNIT` for each clause head; `that` and `one` by tag.
- [ ] **M3.6** `obligations` subcommand and tool; appendix C gives the 12 obligations of the M3 kinds.
- [ ] **M3.7** Reading model (`Read/Reading.lean`, `Wire/Reading.lean`, §7.4): reader record, chains, units, answers, gist; merge of sections by id.
- [ ] **M3.8** `READ-WF-*` for L3 and L4 (`Read/Chain.lean`, `Read/Unit.lean`): ids resolve, spans lie in their paragraph, contexts form a tree.
- [ ] **M3.9** `READ-COVER`: a unit for each sentence; clause heads; no partial overlap.
- [ ] **M3.10** `Oblig/Discharge.lean` (§8.3): typed answers, `na`, antecedent before anaphor unless `cataphoric`, `OBL-OPEN`, `na` rates.
- [ ] **M3.11** `reading_put` subcommand and tool; storage with stamps; the same content twice changes nothing.
- [ ] **M3.12** `blind_packet` subcommand and tool (§9.2): new reader id; a test proves that the packet holds no intent sheet, reading, finding, earlier version or path.
- [ ] **M3.13** `intent_put` (`Read/Intent.lean`, §9.3).
- [ ] **M3.14** `Read/Diff.lean`, answers: agreement for `REF`, `CONN`, `ATTR`, `QUEST`; contested obligations; rates for each kind, labelled with the readers.
- [ ] **M3.15** `Read/Diff.lean`, structure: units, thesis; intent sheet against a reading; findings `DIFF-<KIND>`; `diff` subcommand and tool.
- [ ] **M3.16** Flags `not-independent` and `corroborated` (§9.1, §9.5); the report lists readers with their independence.
- [ ] **M3.17** Rules refined by a reading: `STY-S03` (`QUEST` rhetorical), `STY-T05` (`STANCE` none).
- [ ] **M3.18** Protocol texts `kit/protocols/*.md` (§15.1), served by `guide`.
- [ ] **M3.19** Subagent files `kit/agents/*.md` and `kit/skill/SKILL.md` (§15.2, §15.3); field names checked against the current Claude Code documents.
- [ ] **M3.20** Evaluation set E3 and its scripts in `eval/` (§17.2): passages, defect variants, detection rate.

## M4 Coherence (T3)

Accept (§18): the M4 threshold; the background probe lists the technical terms of a fixture exactly.

- [ ] **M4.1** Obligation kinds `MODAL`, `QUANT`.
- [ ] **M4.2** Obligation kinds `SCOPE`, `NEGC`, `TERM`; appendix C gives 15 obligations.
- [ ] **M4.3** Map (`Arg/Map.lean`, §11.1): propositions, steps, attacks, thesis; `READ-WF-*` for L5; two-way grounding (§8.3).
- [ ] **M4.4** Profiles (`profiles/*.json`, wire format): background terms, accepted grounds, bare claims.
- [ ] **M4.5** Reader state (`State/RState.lean`, `State/Step.lean`): `RState`, `Ground`, `stepUnit`, `trace`; both total.
- [ ] **M4.6** Term findings: `READ-TERM-UNDEF`, `READ-TERM-LATE`, `READ-TERM-CIRC`, `READ-TERM-REDEF`.
- [ ] **M4.7** Reference and pointer findings: `READ-REF-NONE`, `READ-REF-RIVAL`, `READ-PROM-UNPAID`, `READ-BACK-MISSING`, `READ-QUEST-OPEN`.
- [ ] **M4.8** Claim findings: `READ-CLAIM-BARE`, `READ-THESIS-NONE`, `READ-ORPHAN`.
- [ ] **M4.9** Inference findings: `READ-INFER-UNMARKED`, `READ-MARK-NOINFER`, `READ-PREM-LATE`.
- [ ] **M4.10** Supposition findings: `READ-SUPP-OPEN`, `READ-SUPP-LEAK`.
- [ ] **M4.11** Dialectic findings: `READ-OBJ-OPEN`, `READ-ATTR-UNCLEAR`, `READ-COMMIT-CLASH` (without forms).
- [ ] **M4.12** Repairs table: each finding message ends with the repairs of its check (§10.2).
- [ ] **M4.13** Background probe (`State/Probe.lean`): `READ-BACKGROUND`.
- [ ] **M4.14** Schemes (`Arg/Scheme.lean`): port of the scheme list, typed premise slots, critical questions; `ARG-SHAPE`, `ARG-SLOT-OPEN`.
- [ ] **M4.15** Attacks and labels (`Arg/Attack.lean`, `Arg/Label.lean`): well-formed attacks, grounded labelling, second labelling, `ARG-CQ`, `ARG-THIN`, `ARG-BARE`.
- [ ] **M4.16** Proposition status and the two changes of §11.2: `ARG-STRICT-UNPROVED`, `ARG-THESIS-OUT`.
- [ ] **M4.17** `check` subcommand and tool for T3; undischarged obligations block T3 for their paragraph (§8.3).
- [ ] **M4.18** `reader_state` subcommand and tool.
- [ ] **M4.19** Rules that need a reading: `STY-S01`, `STY-S08`, `STY-S12`, `STY-T08`; `STY-P02` with an abstract subject (D45).
- [ ] **M4.20** Rules that need a reading: `STY-P04`, `STY-P05`, `STY-P06`, `STY-C03` to `STY-C06`.
- [ ] **M4.21** Rules that need a reading: `STY-E01` and `STY-E04` (asserted units), `STY-Q01`.
- [ ] **M4.22** Performance: `check` at T3 on 5,000 words in under 3 seconds; documents cover T3.

## M5 Validity (T4)

Accept (§18): the M5 threshold; appendix C gives the stated findings; the coverage of the tactic set is reported.

- [ ] **M5.1** `Logic/Form.lean`: `Term`, `Form`, signature.
- [ ] **M5.2** `Logic/Parse.lean`: lexer and grammar of §11.3; names to de Bruijn indices; closed forms; arities; `box` and `dia` parse and the checker rejects them.
- [ ] **M5.3** `Logic/Den.lean`: `Model`, `Form.den`, `Entails`.
- [ ] **M5.4** `Logic/Prop.lean`: `propValid` and the proof `propValid_sound`.
- [ ] **M5.5** `Logic/FinModel.lean`: `FinModel`, `evalFin`, the proof `evalFin_iff`.
- [ ] **M5.6** `countermodel_refutes` and `model_satisfies`, proved.
- [ ] **M5.7** `Logic/Search.lean`: search for finite models and countermodels, sizes 1 to `max_domain`, with a budget.
- [ ] **M5.8** Random tests: `propValid` and the search against brute-force enumeration (§17.1).
- [ ] **M5.9** `Logic/Tactic.lean`: the macro `baroco_fo` with its three scripts.
- [ ] **M5.10** Proof runner: write the Lean file for a step, run `lake env lean` with a budget, read `#print axioms`, reject each axiom outside the permitted three (§11.6 step 3c).
- [ ] **M5.11** `Logic/Say.lean`: forms and countermodels in controlled English (§11.8).
- [ ] **M5.12** L6 wire format and `READ-WF-*` for forms: signature, forms, alternatives, liberties, lexical map, `"form": null` with a reason (§11.4).
- [ ] **M5.13** `Logic/Verdict.lean`, steps 1 to 3: well-formedness, consistency (`LOG-INCONSISTENT`), validity; verdicts valid, invalid, unknown (`LOG-UNKNOWN`).
- [ ] **M5.14** Verdict step 4: `LOG-IDLE`, `LOG-CIRCULAR`.
- [ ] **M5.15** Verdict step 5: `LOG-GAP` with the countermodel in words; bridge premises; trivial bridges.
- [ ] **M5.16** Verdict steps 6 and 7: `LOG-ALT`, `LOG-EQUIVOC`.
- [ ] **M5.17** `LOG-DRIFT`; `READ-COMMIT-CLASH` with forms; labels use verdicts (§11.2 change 1).
- [ ] **M5.18** `check` for T4; round-trip review: renderings, the `reviews` section, `LOG-ROUNDTRIP`.
- [ ] **M5.19** Appendix C from source text to report, with the five stated findings; CI runs it.
- [ ] **M5.20** Evaluation set E2: 60 arguments with known status; a script reports the share with a verdict and the coverage of the tactic set. If the coverage is under 70%, add a tableau prover (§11.6).
- [ ] **M5.21** Performance: a propositional step in under 0.2 seconds; documents cover T4.

## M6 Certification (T5)

Accept (§18): the certificate for appendix C builds and lists only permitted axioms; a certificate for a 2,000-word document builds in under 10 minutes.

- [ ] **M6.1** `Cert/Gen.lean`: literals for words, syntax rows, lexicon classes, obligations, the reading, the map and the forms.
- [ ] **M6.2** `#guard` lines that tie each literal to its workspace file.
- [ ] **M6.3** Theorems `cover_ok`, `syntax_wf`, `obligations_are`, `open_obligations`.
- [ ] **M6.4** Theorems `style_<pack>`, `trace_<profile>`, `labels`.
- [ ] **M6.5** Theorems `step_<id>_valid` and `step_<id>_invalid`; a theorem that states failure when a check fails.
- [ ] **M6.6** `#print axioms` for each theorem; the generator rejects each axiom outside the permitted three.
- [ ] **M6.7** `certify` and `job` subcommands and tools: a job handle, one Lean job at a time, `certificate.json` (§16).
- [ ] **M6.8** Optional replay with the kernel checker of the toolchain; the result is recorded.
- [ ] **M6.9** Kernel cost: numbered forms and classes where a paragraph takes more than 2 seconds; the 2,000-word limit.

## M7 Extensions

Each task is separate (§18).

- [ ] **M7.1** Modal steps: Kripke models, frame conditions, search on finite frames (§11.9).
- [ ] **M7.2** Obligation kinds `DEF`, `CMP`, `EX`.
- [ ] **M7.3** Obligation kinds `QUOTE`, `CITE`; `STY-Q02` against registered source texts.
- [ ] **M7.4** The parser reader as an optional extra; `DIFF-ATTACH` (§9.6).
- [ ] **M7.5** `report` with `format: argdown` (§13).
- [ ] **M7.6** Evaluation set E4 and the agreement measures (port of `eval/analyze.py`).
