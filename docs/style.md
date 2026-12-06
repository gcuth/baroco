# Style rules

A style rule is a total function from a document to *hits*, plus a line of configuration: an id, a title, the layers it needs, a severity and, for some rules, a budget. A hit points at the words that break the rule. The rules live in `Baroco/Style/`; each has a fixture file in `fixtures/rules/`. They are grouped in five packs.

| Pack | Rules | About |
|---|---|---|
| `tropes` | `STY-W`, `STY-T`, `STY-C`, `STY-S01`–`S09`, `STY-P01`–`P03` | stock phrasing and rhetorical habits |
| `clarity` | `STY-S10`–`S18`, `STY-P04`–`P06` | sentence structure: who does what, and how sentences connect |
| `format` | `STY-F` | characters and Markdown structure |
| `estimative` | `STY-E` | words of likelihood and confidence (the ICD 203 scale) |
| `scholarly` | `STY-Q` | quotations and their sources |

`doc_open` and `style_check` run every pack unless the call names some in `packs`. The report always runs all of them. The `estimative` pack is for texts that give estimates of likelihood; leave it out for other texts.

## How rules run

### Layers

A rule *needs* some layers and may be *refined by* others. It runs as soon as the layers it needs are present. A refining layer makes its result narrower or more complete; without it the result is an approximation, and every response says so: `Run without the layer syntax: STY-W04, STY-W06, STY-T06.` A rule whose needed layer is absent does not run, and the response says that too: `Not run, because the layer syntax is absent: STY-W09.`

The layers are `words`, `markdown` (the block structure), `syntax` (the annotation in force for a paragraph), `reading` (the well-formed readings of the version) and `sources` (registered source texts). A rule that needs syntax reads only the paragraphs that have an annotation in force, and its budget counts only their words.

### Sentences

Without a syntax annotation, a paragraph is cut into *provisional* sentences at `.`, `?`, `!` and `…`, with exceptions for known abbreviations, initials, and an end mark before a lower-case word. The cut can be wrong, which is why every rule that reads sentences is refined by syntax. With an annotation in force, the sentences are the annotation's.

### What rules skip

Code and mathematics have no words. A hit that lies entirely inside double quotation marks or a block quotation is dropped, because those words are not the author's. The `format` pack and the quotation rules are the exceptions: they are about the characters and the quotations themselves.

### Budgets

A rule with a budget reports only the hits beyond it. `{"limit": 2}` allows two hits per document. `{"limit": 1, "per": 200}` allows one per 200 words, rounded up. `{"limit": 1, "per": 10, "unit": "clauses"}` counts clauses instead of words.

### Two severities

Some rules react more strongly to one kind of hit: `STY-P01` warns about a short sentence but bans a paragraph that is one short sentence. The stronger hits are always findings; the budget does not cover them.

### Readings

A version can hold readings by several readers, and none is privileged. A rule that reads a reading therefore evaluates the document once per reader:

- A finding that the rule gives from the words alone names no reader, so it keeps its id and decision as readers come and go. It survives as long as at least one reader's view still produces it.
- A finding that appears only under one reader's reading names that reader, and carries the flag for that reader's independence (`not-independent` or `corroborated`).

For example, `Of course` is a warning under `STY-T05`. If reader `a1` answers its `STANCE` obligation with no supporting unit, the hit becomes a ban for `a1`. If `a1` is the only reader, the report shows the ban and not the warning; if a second reader does find support, it shows both.

### Analysis-dependent hits

If a hit disappears under a live alternative attachment recorded in the syntax annotation, the finding is flagged `analysis-dependent` and its message names the word.

### Document-level findings

A rule can report on the document as a whole (`STY-C07`). Such a finding has no paragraph, span or quote, and the report lists it under "Document".

### Order

Findings are in text order: by paragraph, then by first word, then by end of span, then by rule id. Document-level findings come last.

## Catalogue

"Needs" lists the layers a rule requires; a layer in parentheses refines it. Severity `ban` is reported as an error.

### `tropes`: words and phrases

| Rule | Finds | Needs | Severity |
|---|---|---|---|
| `STY-W01` Emphasis adverb | a word of class `emphasis-adverb` (`quietly`, `fundamentally`) | words | ban |
| `STY-W02` Stock vocabulary | class `stock` (`delve`, `robust`) | words | ban |
| `STY-W03` Grand noun | class `grand-noun` (`tapestry`, `landscape`), unless the word is registered `technical` | words | ban |
| `STY-W04` Doing work | a form of `do`, then at most three words, then `work`, with no punctuation, negation or second `do` between. With syntax: only if `work` depends on that `do` and the subject is not a person | words (syntax) | ban |
| `STY-W05` Force word | class `force-word` (`press`, `strain`), unless registered `technical` | words | ban |
| `STY-W06` Copula substitute | class `copula-substitute` (`serves as`). With syntax, also `mark` or `represent` with a noun object and a non-person subject | words (syntax) | ban |
| `STY-W07` Sincerity marker | class `sincerity` (`honestly`, `to be frank`) | words | ban |
| `STY-W08` Intensifiers | class `intensifier` | words | warn, over 1 per 200 words |
| `STY-W09` Adverb load | an adverb in `-ly` outside class `plain-ly` (`only`, `early`) | syntax | warn, over 2 per 100 words |
| `STY-T01` False suspense | class `suspense` (`here's the thing`) | words | ban |
| `STY-T02` Classroom frame | class `classroom` (`let's unpack`) | words | ban |
| `STY-T03` Analogy frame | class `analogy` (`think of it as`) | words | warn |
| `STY-T04` Invitation to imagine | class `imagine` | words | ban |
| `STY-T05` Asserted obviousness | class `obvious` (`clearly`, `of course`) | words (reading) | warn; ban for a reader who finds nothing in the text that supports the claim |
| `STY-T06` Inflated stakes | a `significance` word directly before a `vague` noun, or a `scope` word before a `trend` noun. With syntax, the tree decides which word modifies which | words (syntax) | ban |
| `STY-T07` Vague attribution | in a sentence with no citation: a `weasel` phrase (`experts say`), or an agentless passive of an `attribution` verb (`is seen as`) | syntax, markdown | ban |
| `STY-T08` Coined label | a noun phrase headed by a `problem-noun` (`paradox`, `trap`) with a modifier that says what it is about: `the complexity trap`. A head registered `technical` is exempt | syntax (reading) | warn; ban for a reader when the label recurs and no unit defines it |
| `STY-T09` Hype or filler | classes `hype` and `filler` | words | ban |
| `STY-T10` Staged candour | class `candour` (`full disclosure`) | words | warn |

### `tropes`: sentences and paragraphs

| Rule | Finds | Needs | Severity |
|---|---|---|---|
| `STY-S01` Denial then correction | each `NEGC` obligation a reader answers: a negation followed by `but`, `rather`, `instead`, a dash or a semicolon | reading | warn; ban when the reader finds nobody who put the denied claim forward |
| `STY-S02` Countdown of denials | two or more sentences in a row that open with `No` or `Not`, then a sentence of at most 8 words that does not | words (syntax) | ban |
| `STY-S03` Question answered at once | a question followed by a non-question of at most 8 words; for a reader, also any question the reader takes as rhetorical | words (syntax, reading) | ban |
| `STY-S04` Repeated openings | three or more sentences in a row with the same first two words | words (syntax) | ban |
| `STY-S05` Triad or semicolon chain | a sentence with two or more semicolons (always a finding). With syntax, also a coordination of exactly three like conjuncts | words (syntax) | warn; triads over 1 per 300 words |
| `STY-S06` Filler transition | class `throat` (`it is worth noting`) | words | ban |
| `STY-S07` Trailing participle | a sentence-final `-ing` clause after a comma whose verb is a `significance-verb`, or whose object is `vague` or `significance` | syntax | ban |
| `STY-S08` Range without a scale | each `RANGE` obligation (`from X to Y`) for which the reader names no scale joining the two ends | reading | warn |
| `STY-S09` Gerund fragment | a sentence whose root is an `-ing` form with no finite verb, after a full sentence | syntax | ban |
| `STY-P01` Short sentence for effect | a sentence of at most 4 words in a longer paragraph; a paragraph that is one sentence of at most 8 words | words (syntax) | warn, over 1 per 300 words; ban for the one-sentence paragraph |
| `STY-P02` Short abstract claim | a sentence of at most 6 words with a `significance` word; for a reader, also one whose subject belongs to an `abstract` chain | syntax (reading) | ban |
| `STY-P03` List written as prose | three sentences, or three paragraphs, in a row that open with an ordinal | words (syntax) | warn |

### `tropes`: composition

| Rule | Finds | Needs | Severity |
|---|---|---|---|
| `STY-C01` Announced conclusion | class `conclusion` (`in conclusion`) | words | ban |
| `STY-C02` Duplicated text | two paragraphs that share at least half of their 5-word runs; a run of 12 or more words that occurs twice | words | ban |
| `STY-C03` Point restated | more than three asserting units express one proposition, not counting the first and last paragraphs | reading | warn |
| `STY-C04` Signposting at every level | each `meta` unit; also a paragraph that both promises and recalls (always a finding) | reading | warn; `meta` units over 1 per 250 words |
| `STY-C05` Concession dismissed | the author concedes a point, then asserts something else, and no step of the map replies to the point | reading | warn |
| `STY-C06` Stacked analogies | three or more `exemplify` units in a row, each a premise of an `analogy` step | reading | warn |
| `STY-C07` Flat rhythm | at least 12 sentences whose lengths have a coefficient of variation under 0.35 | words (syntax) | note |

### `clarity`

Every rule in this pack needs a syntax annotation or a reading.

| Rule | Finds | Needs | Severity |
|---|---|---|---|
| `STY-S10` Agentless passive | a passive clause with no `obl:agent` | syntax | warn, over 1 per 10 clauses |
| `STY-S11` Action hidden in a noun | a `nominal` noun (`investigation`) as subject of a `light` verb (`make`, `take`) or a copula | syntax | warn |
| `STY-S12` Inanimate actor | an `animate` verb (`argue`, `believe`) whose actor belongs to a chain of kind `object`, `abstract` or `place` | syntax, reading | warn |
| `STY-S13` Late subject | 12 or more words before the subject of the main clause | syntax | warn |
| `STY-S14` Stacked asides | a sentence of 35 or more words with both a parenthetical and a relative clause | syntax | warn |
| `STY-S15` Noun stack | three or more nouns in a row; a noun registered `technical` ends a stack | syntax | warn |
| `STY-S16` Dramatic dash or colon | a dash or colon that separates two clauses of one sentence | syntax | ban for a dash, warn for a colon |
| `STY-S17` Cleft for emphasis | `it is X that …`; `what … is …` | syntax | warn |
| `STY-S18` Bare relative clause | a restrictive relative clause whose verb has nothing but its subject and the gap | syntax | warn |
| `STY-P04` Closing sentence adds nothing | the last sentence of a paragraph of three or more, if earlier units already express all its propositions and it introduces no chain | reading (syntax) | warn |
| `STY-P05` Unconnected neighbours | two adjacent sentences that share no chain and that no answer of the reader joins | reading (syntax) | warn |
| `STY-P06` Contrast with nothing | a connective the reader takes as a contrast, where the contrasted sentences have no other link | reading (syntax) | warn |

`STY-P04`–`P06` each claim that a reading *lacks* something. They therefore read a sentence only if the reading answers every obligation at its words and the sentence has no silent place (a narrow trigger that raised no question). `STY-P05` and `STY-P06` also require the reading to have at least one chain.

### `format`

These rules are about the characters of a document, so they read quotations too.

| Rule | Finds | Needs | Severity |
|---|---|---|---|
| `STY-F01` Em dashes | `—` or `---` | words | ban, over 2 per document |
| `STY-F02` Bold opening of a list item | a list item that starts with strong emphasis | markdown | ban |
| `STY-F03` Decorative character | arrows, curly quotation marks, bullet characters and the rest of class `decor` | words | ban |
| `STY-F04` Emphasis as structure | a paragraph that starts with emphasis or strong emphasis | markdown | ban |
| `STY-F05` Heading | every heading. **Off by default**; for texts that must have none | markdown | warn |

### `estimative`

| Rule | Finds | Needs | Severity |
|---|---|---|---|
| `STY-E01` Vague likelihood word | `could`, `may`, `might`, `possible`, `possibly`; for a reader, only in a unit the author asserts | words (reading) | warn |
| `STY-E02` Mixed scale terms | terms from both columns of the estimative scale in one document | words | warn |
| `STY-E03` Likelihood and confidence together | a scale term and a confidence level in one sentence | words (syntax) | warn |
| `STY-E04` Certainty word | `certain`, `impossible`, `definitely`, `undoubtedly`, except inside a scale term such as `almost certain`; for a reader, only in a unit the author asserts | words (reading) | warn |

### `scholarly`

| Rule | Finds | Needs | Severity |
|---|---|---|---|
| `STY-Q01` Quotation with no source | each `QUOTE` obligation for which the reader finds no source named in the text | markdown, reading | ban |
| `STY-Q02` Quotation not found in its source | a quotation whose words do not occur in the registered text of its cited source | markdown, sources (syntax) | ban |
| `STY-Q03` Quotation with no locator | a quotation whose citation gives no page or section | markdown (syntax) | warn |

`STY-Q02` needs the text of the source, registered with `source_put` under its citation key. A citation belongs to a quotation when both are in one sentence. The rule checks a quotation only if every source it cites is registered. It compares words, ignoring case and punctuation. Mark omissions with an ellipsis (`...` or `…`) and additions with square brackets. Certificates do not cover this rule: the source texts are not part of a certificate.

`STY-Q03` reads citations in pandoc form: `[@smith2020, p. 12]` or `@smith2020 [p. 12]`. A locator is recognised by a digit, `§` or `¶`, so a page in Roman numerals is missed; waive the rule for such a block.

## Who is a person, what is a term

Several rules ask who performs the action of a clause. With a syntax annotation the answer is the clause's subject (a conjunct shares the subject of the clause before it; a relative clause's subject stands for the noun it modifies). A *person* is a proper noun, or a word whose form or lemma is in class `person`. So `we do the hard work` and `Kant does the work` are fine, and `the distinction does a lot of work` is a hit.

A *declared term* is a word with the register `technical` in the lexicon. `STY-W03`, `STY-W05`, `STY-S15` and `STY-T08` leave declared terms alone. See [lexicon.md](lexicon.md).

## Waivers

An author can waive one rule for one block with an HTML comment on its own lines before the block:

```markdown
<!-- baroco: allow STY-F01 because the dashes are in a quoted title -->
The book has the title "Words --- and things --- in order".
```

The rule then drops its hits in that block; they are not findings and do not count against a budget. A response names the waived blocks (`Waived in the source: STY-F01 in p03.`), and the report lists every waiver with its reason and the number of hits it hides. A comment that starts with `baroco:` but is not a valid waiver (wrong form, unknown rule, no block after it) is itself a finding, `SRC-WAIVER`.

A single finding can also be waived with `finding_set`. The report lists those too. No waiver is silent.

## House settings

The owner adjusts rules in `lexicon/house.json` (for every workspace) or in a workspace's local lexicon, under `rules`:

```json
{"schema": "baroco/0.1", "cls": {},
 "rules": {"STY-W08": {"severity": "note", "budget": {"limit": 1, "per": 100}},
           "STY-F01": {"off": true},
           "STY-F05": {"off": false}}}
```

A severity set here applies to every finding of the rule, including a rule with two severities. Every response lists each rule with its effective severity and budget and its status: `run`, `not-run` (a needed layer is absent) or `off`.

## Certified packs

A rule cannot flag a word that nobody has classified. The `clarity` pack depends on two open-ended classes (`animate` verbs and `nominal` nouns), so the report says whether the pack is *certified* for a document: every paragraph has a syntax annotation in force, and the lexicon audit has no undecided verb or noun. The other packs read closed classes and need no audit. See [lexicon.md](lexicon.md#audit).
