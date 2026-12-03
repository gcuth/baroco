# Sources of the lexicon

`base.json` holds the closed word classes for every text.

Many classes come from `tools/house/base-lexicon.json` of StoryLangLib (github.com/kiranandcode/StoryLangLib, commit `47f8343`, MIT licence; the notice is in `LICENSES/StoryLangLib.txt`). That file names its own sources: a list of words that language models use too often, a set of house rules, and the Wikipedia page "Signs of AI writing".

Changes for this project:

- The class `buzz` of the source is the class `stock` here, without the nouns that are in `grand-noun` and without the connectives `additionally`, `furthermore` and `moreover`.
- A member of more than one word is a list of words as the tokenizer of this project gives them. For example, `it's worth noting` is `["it", "'s", "worth", "noting"]`.
- The classes that only the rules of the source use are not here: `agent`, `and`, `that`, `wh`, `us`, `inflation`, `fusedbe` and `deontic`.
- The classes that the rule catalogue of the specification names, and that the source does not have, are new: `abbreviation`, `analogy`, `candour`, `certainty`, `classroom`, `conclusion`, `confidence`, `copula-substitute`, `copula-verb`, `decor`, `denial`, `do`, `em-dash`, `emphasis-adverb`, `estimative-first`, `estimative-second`, `force-word`, `grand-noun`, `imagine`, `likelihood-vague`, `nominal`, `not`, `obvious`, `ordinal`, `person`, `plain-ly`, `problem-noun`, `significance-verb`, `sincerity` and `suspense`.
- The classes `do` and `not` hold the forms of these two words. The rule `STY-W04` reads them.
- The class `person` holds pronouns and nouns for people. The rules that ask who does an action read it: with a syntax annotation, `STY-W04` gives no finding if the subject is a person, and `STY-W06` gives none for a verb with such a subject. A proper noun is a person for these rules too.
- The class `copula-verb` holds the lemmas of the verbs that can stand for a form of `be`: `mark` and `represent` (`STY-W06`, with a syntax annotation).
- The class `nominal` holds the lemmas of nouns that name an action, such as `investigation` and `decision`. The rule `STY-S11` reads it, with the classes `light` and `be`. The list is a start: a noun such as `analysis` also names a result, so remove a member in the local lexicon where it gives wrong findings.
- The class `plain-ly` holds the adverbs in `-ly` that do not count for the adverb load (`STY-W09`), such as `only` and `early`.
- The class `denial` holds the words that open a denial (`STY-S02`). The class `ordinal` holds the words that open a point of a list (`STY-P03`), with `finally` and `lastly`.
- The two classes `estimative-first` and `estimative-second` hold the two columns of terms of the estimative scale of ICD 203.

`triggers.json` holds the starting triggers: the forms that raise an obligation. They are the triggers of the specification of this project (`docs/SPEC.md`, appendix B) for the kinds of obligation of this build. The relations of each connective (`types`) and the parts of speech of each narrow form (`narrow`) are decisions of this project: decision D51 in `TODO.md` gives them. The trigger `on * 's account` is `on X's account` of the appendix, and `himself`, `herself`, `itself` and `themselves` are its reflexives. The forms of the kinds `NEGC` and `RANGE` are not in the appendix: they are the words of the patterns of the rules `STY-S01` and `STY-S08` of appendix A.

`house.json` holds the additions of the owner. It starts with no class.

`common-words.txt` holds the forms that each reader knows: one key on each line. A word of a draft that is not in the list needs a decision in the local lexicon.

The list comes from SCOWL (Spell Checking Oriented Word Lists) by Kevin Atkinson, version 2020.12.07 (wordlist.aspell.net; the SHA-256 of the archive `scowl-2020.12.07.tar.gz` is `5587667caa20c4891390c2d42dbb4d5c4c3f41bee77af1457ece3ba23fb859cc`). SCOWL permits use, change and distribution with its copyright notices: they are in `LICENSES/SCOWL.txt`.

Changes for this project:

- The list has the files `<spelling>-words.<size>`, `<spelling>-upper.<size>` and `<spelling>-contractions.<size>` of the directory `final`, for the spellings `english`, `american`, `british`, `british_z`, `canadian` and `australian`, and for each size up to 50. This is the size of a medium dictionary. The list thus has the words of each of these spellings, the capitalized words that a dictionary has, and words with an apostrophe such as `o'clock`. It has no compound with a hyphen.
- A form is written as its key: ASCII letters in lower case.
- A form with the ending `'s` is not in the list, because the tokenizer cuts this ending from a word.

`mcp/tests/common_words.py` makes the list from the directory `final` of the archive.
