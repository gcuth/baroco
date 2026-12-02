import Baroco.Source.Block

/-!
# Provisional sentences

Before a syntax annotation exists, the server splits a paragraph into
sentences from end marks and a list of abbreviations. A rule that uses this
split says so. The sentences of a syntax annotation replace it.

A sentence ends at `.`, `?`, `!`, `…` or a run of full stops, with two
exceptions. A full stop after an abbreviation or after a single letter other
than `I` does not end a sentence. No end mark ends a sentence before a word in
lower case or before `,`, `;` or `:`. Closing quotation marks, closing
brackets and more end marks after an end mark stay with the sentence, so `?!`
ends one sentence. The straight quotation mark `"` closes a sentence only if
the sentence has an open quotation; if not, it opens the next sentence.

The split is a heuristic, and a wrong split is possible. For example, an
abbreviation at the end of a sentence hides the end.
-/

namespace Baroco.Source

/-- Is `form` a mark that can end a sentence?

The test reads the characters as a list: the kernel does not evaluate `String.all`. -/
def isEndMark (form : String) : Bool :=
  form == "?" || form == "!" || form == "…" ||
  (!form.isEmpty && form.toList.all (· == '.'))

/-- Is `form` a closing quotation mark or a closing bracket? -/
def isCloser (form : String) : Bool := ["\"", "'", "”", "’", ")", "]"].contains form

/-- Does the word `form` stay with a sentence that an end mark closed? A closing mark and
one more end mark do. -/
def joinsEnd (form : String) : Bool := isCloser form || isEndMark form

/-- Is `form` a single letter that takes a full stop, as in `J.` or in `e.g.`? The word `I`
is not: it can end a sentence. -/
private def isInitial (form : String) : Bool :=
  match form.toList with
  | [c] => c.isAlpha && c != 'I'
  | _ => false

/-- Can a sentence start with the word `form`? A word in lower case, and a comma, a semicolon
or a colon, continue the sentence before them. -/
private def canStart (form : String) : Bool :=
  !([",", ";", ":"].contains form) && !(form.toList.head?.any Char.isLower)

/--
Does the word `form` end a sentence?

`before` is the form of the word before it, and `after` are the forms of the
words after it. The first word of `after` that does not stay with the sentence
decides: it must be a word that can start a sentence.
-/
def endsSentence (isAbbreviation : String → Bool) (before : Option String) (form : String)
    (after : List String) : Bool :=
  isEndMark form &&
  !(form == "." && before.any fun word => isAbbreviation (formKey word) || isInitial word) &&
  ((after.dropWhile joinsEnd).head?.all canStart)

/-- The straight quotation mark. It opens a quotation and it closes one. -/
def straightQuote : String := "\""

/--
The sentences of some words from the word number `index` on.

`start` is the number of the first word of the current sentence, `before` is
the form of the word before `index`, and `ended` says that an end mark closed
the current sentence, so that only closing marks and end marks can still join
it. `quoted` says that the current sentence has a straight quotation mark with
no partner: only then does the next straight quotation mark close the
sentence. If not, the mark opens the next sentence.
-/
private def sentencesFrom (isAbbreviation : String → Bool) (start index : Nat)
    (before : Option String) (ended quoted : Bool) : List String → List Span
  | [] => if start < index then [⟨start, index⟩] else []
  | form :: rest =>
    let ends := endsSentence isAbbreviation before form rest
    let isQuote := form == straightQuote
    let joins := if isQuote then quoted else joinsEnd form
    if ended && !joins then
      ⟨start, index⟩ ::
        sentencesFrom isAbbreviation index (index + 1) (some form) ends isQuote rest
    else
      sentencesFrom isAbbreviation start (index + 1) (some form) (ended || ends)
        (quoted != isQuote) rest

/-- The provisional sentences of the words of a paragraph: spans that cover the words in
order. `isAbbreviation` says whether the key of a form is an abbreviation. -/
def sentences (isAbbreviation : String → Bool) (words : List Word) : List Span :=
  sentencesFrom isAbbreviation 0 0 none false false (words.map (·.form))

end Baroco.Source
