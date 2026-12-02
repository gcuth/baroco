# Sources of the lexicon

`base.json` holds the closed word classes for every text.

Many classes come from `tools/house/base-lexicon.json` of StoryLangLib (github.com/kiranandcode/StoryLangLib, commit `47f8343`, MIT licence; the notice is in `LICENSES/StoryLangLib.txt`). That file names its own sources: a list of words that language models use too often, a set of house rules, and the Wikipedia page "Signs of AI writing".

Changes for this project:

- The class `buzz` of the source is the class `stock` here, without the nouns that are in `grand-noun` and without the connectives `additionally`, `furthermore` and `moreover`.
- A member of more than one word is a list of words as the tokenizer of this project gives them. For example, `it's worth noting` is `["it", "'s", "worth", "noting"]`.
- The classes that only the rules of the source use are not here: `agent`, `and`, `that`, `wh`, `us`, `inflation`, `fusedbe` and `deontic`.
- The classes that the rule catalogue of the specification names, and that the source does not have, are new: `abbreviation`, `analogy`, `candour`, `certainty`, `classroom`, `conclusion`, `confidence`, `copula-substitute`, `decor`, `denial`, `do`, `em-dash`, `emphasis-adverb`, `estimative-first`, `estimative-second`, `force-word`, `grand-noun`, `imagine`, `likelihood-vague`, `not`, `obvious`, `ordinal`, `problem-noun`, `significance-verb`, `sincerity` and `suspense`.
- The classes `do` and `not` hold the forms of these two words. The rule `STY-W04` reads them.
- The class `denial` holds the words that open a denial (`STY-S02`). The class `ordinal` holds the words that open a point of a list (`STY-P03`), with `finally` and `lastly`.
- The two classes `estimative-first` and `estimative-second` hold the two columns of terms of the estimative scale of ICD 203.

`house.json` holds the additions of the owner. It starts with no class.
