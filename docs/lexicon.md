# Lexicon

The style rules and the obligations are driven by data: word classes, registers and triggers. This document describes those files and how to change them. [`lexicon/NOTICE.md`](../lexicon/NOTICE.md) records where the data comes from.

## Files

| File | Holds | Changed by |
|---|---|---|
| `lexicon/base.json` | the closed word classes that apply to every text | the project |
| `lexicon/triggers.json` | the starting triggers: forms that raise an obligation | the project |
| `lexicon/house.json` | the owner's additions and rule settings, for every workspace | the owner |
| `.baroco/lexicon/local.json` | decisions for one workspace | the `lexicon` tool, or the owner |
| `lexicon/common-words.txt` | about 69,000 forms that every reader is taken to know | nobody |

The four JSON documents merge in the order base, triggers, house, local. A later document only adds, with two exceptions: `drop` removes a member from a class, and a later `register`, `sense` or trigger replaces an earlier one for the same word. Every report lists the drops and the reader-added members under "Lexicon overrides", so no override is silent.

## Classes

```json
{"schema": "baroco/0.1",
 "cls": {"stock": ["delve", "robust", "leverage/VERB"],
         "throat": [["it", "is", "worth", "noting"]]},
 "drop": {"stock": ["robust"]}}
```

A member of a class is one of three kinds.

| Kind | Example | Matches |
|---|---|---|
| a form | `"delve"` | a word with this form; with a syntax annotation in force, also a word with this lemma |
| a multiword member | `["it", "is", "worth", "noting"]` | these forms in a row within one paragraph |
| a lemma with a part of speech | `"leverage/VERB"` | a word with this lemma and tag, only where a syntax annotation is in force |

Because lexical rules run before any syntax annotation exists, the base lexicon lists the inflected forms of a verb one by one.

Words are compared by *key*: ASCII letters in lower case, with `'` for either apostrophe and `-` for any hyphen. So `Here’s` matches `here` + `'s`. A letter outside ASCII keeps its case (`École` does not match `école`), and a one-character mark is its own key.

## Registers and senses

```json
{"register": {"supervenience": "technical", "kant": "proper"},
 "sense": {"cause": ["efficient", "final"]}}
```

A word that is not in `common-words.txt` and belongs to no class needs a *register*:

| Register | For |
|---|---|
| `technical` | a term of a field. The first use raises a `TERM` obligation, the coherence checks ask where it is defined, and several style rules exempt it |
| `proper` | a proper name |
| `rare` | an uncommon word that is not a term |
| `plain` | an ordinary word; also the way to say "this verb or noun belongs in no class" |

A term with a multiword name has no entry of its own: register its nouns.

If a text uses a technical term in more than one sense, list the senses under `sense` (two or more ids of lower-case letters, digits and hyphens). Every use of the term then raises a `TERM` obligation that asks which sense is meant.

## Triggers

A trigger is a form, or forms in a row, that raise an obligation: a question the server puts to a reader. Triggers are keyed by obligation kind.

```json
{"trigger": {"CONN": {"therefore": {"types": ["inference"]},
                      "since": {"types": ["inference", "explanation", "temporal"]},
                      "for": {"types": ["inference", "explanation"], "narrow": ["SCONJ", "CCONJ"]}},
             "REF": {"it": {}, "the former": {}, "that": {"narrow": ["PRON", "DET"]}},
             "ATTR": {"on * 's account": {}}}}
```

- Forms are lower case, separated by single spaces, as the tokenizer produces them (`kant's` is `kant` + `'s`). `*` stands for any one word and cannot come first.
- Within a kind the longest trigger wins at a word, so `even if` raises one `CONN`. Different kinds do not hide each other: `it follows that` raises a `CONN`, and its `it` raises a `REF`.
- A `CONN` trigger lists the relations it can signal in `types`.
- A **narrow** trigger names parts of speech. It raises an obligation only where a syntax annotation in force gives its first word one of those tags. Most uses of `that` are not pronouns and most uses of `for` are prepositions, so without syntax they ask nothing. Every such *silent place* is counted in the report.
- Some kinds are raised by a pattern over several forms, and their triggers carry a flag for the role each form plays:

| Kind | Raised by | Flag |
|---|---|---|
| `SCOPE` | a sentence with two or more scope-bearing items (the `SCOPE`, `MODAL` and `QUANT` forms together) | `"weak": true` for `a`, `an`, `some`: a sentence whose items are all weak raises nothing |
| `NEGC` | a negation (`not`, `n't`, `never`, `no`) followed by a correction form | `"correction": true` for `but`, `rather`, `instead`, dashes and the semicolon |
| `CMP` | a comparative with no `than` after it | `"end": true` for `than` |
| `RANGE` | `from` with a later `to` in the same sentence | `"end": true` for `to` |

The kinds with triggers are `REF`, `CONN`, `ATTR`, `STANCE`, `PROM`, `BACK`, `SCOPE`, `MODAL`, `QUANT`, `NEGC`, `CMP`, `EX` and `RANGE`. The other kinds (`UNIT`, `QUEST`, `TERM`, `DEF`, `QUOTE`, `CITE`) come from sentence structure, registers, syntax and markup. The [manual](../kit/usage.md) describes what each obligation asks.

Attitude verbs (`believes`, `knows`) bear scope but are not in the starting triggers. Add the ones your texts need to the `SCOPE` kind in `house.json`.

## Audit

A rule cannot flag a word that nobody has classified, so `lexicon` with `op: "audit"` lists what is undecided in a document. Each word appears once, with its count and first place.

| List | Contains | Needs |
|---|---|---|
| `undecided` | words that are not common, have no register and are in no class | nothing; with syntax it reads lemmas, so one decision covers every inflection |
| `verbs` | verbs with no decision on class `animate` (things only a person does: `argue`, `believe`) | syntax |
| `nouns` | nouns that look like nominalisations (by suffix: `-tion`, `-ment`, `-ance`, `-ity`, …) with no decision on class `nominal` | syntax |

Words with a digit, single characters and clitics such as `n't` need no decision. A hyphenated compound needs none if each of its parts needs none.

A verb or noun has a decision once its form or lemma has any entry in the lexicon: membership of the class decides for it, and any other entry (such as the register `plain`) decides against.

The report repeats the two syntax lists under "Lexicon audit" and says whether the `clarity` pack is certified: every paragraph has an annotation in force, and both lists are empty.

## Recording decisions

`lexicon` with `op: "put"` records decisions in the workspace's local lexicon, each with the name of the reader who made it:

```json
{"op": "put", "reader": "b1",
 "entries": {"register": {"supervenience": "technical", "rise": "plain"},
             "cls": {"animate": ["argue"]},
             "sense": {"cause": ["efficient", "final"]}}}
```

- A later register for a word replaces the earlier one.
- A class member can be a form or a `lemma/TAG`. Multiword members are written into a lexicon file by hand. A member that a lexicon document has dropped cannot be put back this way (`dropped-member`).
- Senses require the word to be `technical`, already or in the same call (`not-a-term`).

The report lists every word of the document that has a register, and who decided it, under "Registers".

A wrong class member produces wrong findings in every later document of the workspace, so record what a reader of the text actually decided; do not guess.

## Common words

`common-words.txt` comes from SCOWL up to size 50 (a medium dictionary), with every regional spelling, written as keys, one per line. It has no hyphenated compounds and no possessives, because the tokenizer splits `'s` off. No tool changes it. `lexicon/NOTICE.md` records the SCOWL version and how the list is built.
