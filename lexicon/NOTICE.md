# Sources of the lexicon

Where the data in this directory comes from, and what was changed. [docs/lexicon.md](../docs/lexicon.md) describes the formats.

## `base.json`

The closed word classes that apply to every text.

Many classes come from `tools/house/base-lexicon.json` in StoryLangLib (github.com/kiranandcode/StoryLangLib, commit `47f8343`, MIT licence; the notice is in `LICENSES/StoryLangLib.txt`). That file names its own sources: a list of words that language models overuse, a set of house rules, and the Wikipedia page "Signs of AI writing".

Changes made here:

- The source's class `buzz` is `stock` here, without the nouns that are in `grand-noun` and without the connectives `additionally`, `furthermore` and `moreover`.
- A multiword member is a list of words as baroco's tokenizer produces them: `it's worth noting` is `["it", "'s", "worth", "noting"]`.
- Classes that only the source's own rules use are left out: `agent`, `and`, `that`, `wh`, `us`, `inflation`, `fusedbe` and `deontic`.
- These classes are new, for baroco's rule catalogue: `abbreviation`, `analogy`, `candour`, `certainty`, `classroom`, `conclusion`, `confidence`, `copula-substitute`, `copula-verb`, `decor`, `denial`, `do`, `em-dash`, `emphasis-adverb`, `estimative-first`, `estimative-second`, `force-word`, `grand-noun`, `imagine`, `likelihood-vague`, `nominal`, `not`, `obvious`, `ordinal`, `person`, `plain-ly`, `problem-noun`, `significance-verb`, `sincerity` and `suspense`.

Notes on some of the new classes:

- `do` and `not` hold the forms of those two words, for `STY-W04`.
- `person` holds pronouns and nouns for people. Rules that ask who performs an action read it; a proper noun also counts as a person.
- `copula-verb` holds the lemmas of verbs that can stand in for `be`: `mark` and `represent` (`STY-W06`).
- `nominal` holds lemmas of nouns that name an action, such as `investigation` and `decision` (`STY-S11`). The list is a start. A noun such as `analysis` also names a result, so drop a member in the local lexicon where it misfires.
- `plain-ly` holds adverbs in `-ly` that do not count towards the adverb load, such as `only` and `early` (`STY-W09`).
- `denial` holds the words that open a denial (`STY-S02`). `ordinal` holds the words that open a point in a list, including `finally` and `lastly` (`STY-P03`).
- `estimative-first` and `estimative-second` hold the two columns of terms of the ICD 203 estimative scale.

## `triggers.json`

The starting triggers: the forms that raise an obligation. They were chosen for this project. The relations each connective can signal (`types`) and the parts of speech of each narrow form (`narrow`) are this project's judgement, as are the forms for `NEGC`, `CMP`, `EX` and `RANGE`.

## `house.json`

The owner's additions. It starts with no class.

## `common-words.txt`

The forms every reader is taken to know, one key per line. A word of a draft that is not in the list needs a decision in the local lexicon.

The list comes from SCOWL (Spell Checking Oriented Word Lists) by Kevin Atkinson, version 2020.12.07 (wordlist.aspell.net; the SHA-256 of `scowl-2020.12.07.tar.gz` is `5587667caa20c4891390c2d42dbb4d5c4c3f41bee77af1457ece3ba23fb859cc`). SCOWL permits use, modification and distribution with its copyright notices, which are in `LICENSES/SCOWL.txt`. `mcp/tests/common_words.py` builds the list from the archive.

Changes made here:

- The list combines the files `<spelling>-words.<size>`, `<spelling>-upper.<size>` and `<spelling>-contractions.<size>` from the archive's `final` directory, for the spellings `english`, `american`, `british`, `british_z`, `canadian` and `australian`, at every size up to 50 (a medium dictionary). It therefore has the words of each spelling, the capitalised words a dictionary lists, and words with an apostrophe such as `o'clock`. It has no hyphenated compounds.
- Each form is written as its key: ASCII letters in lower case.
- Forms ending in `'s` are left out, because the tokenizer splits that ending off.
