import Baroco.Source.Block

/-!
# Provisional sentences

Before a syntax annotation exists, the server splits a paragraph into
sentences from end marks and a list of abbreviations. A rule that uses this
split says so. The sentences of a syntax annotation replace it.

A sentence ends at `.`, `?`, `!`, `…` or a run of full stops, with two
exceptions. A full stop after an abbreviation or after a single letter other
than `I` does not end a sentence. No end mark ends a sentence before a word in lower case or
before `,`, `;` or `:`. Closing quotation marks and brackets after an end mark
stay with the sentence.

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
words after it.
-/
def endsSentence (isAbbreviation : String → Bool) (before : Option String) (form : String)
    (after : List String) : Bool :=
  isEndMark form &&
  !(form == "." && before.any fun word => isAbbreviation word.toLower || isInitial word) &&
  ((after.dropWhile isCloser).head?.all canStart)

/--
The sentences of some words from the word number `index` on.

`start` is the number of the first word of the current sentence, `before` is
the form of the word before `index`, and `ended` says that an end mark closed
the current sentence, so that only closing marks can still join it.
-/
private def sentencesFrom (isAbbreviation : String → Bool) (start index : Nat)
    (before : Option String) (ended : Bool) : List String → List Span
  | [] => if start < index then [⟨start, index⟩] else []
  | form :: rest =>
    let ends := endsSentence isAbbreviation before form rest
    if ended && !isCloser form then
      ⟨start, index⟩ :: sentencesFrom isAbbreviation index (index + 1) (some form) ends rest
    else
      sentencesFrom isAbbreviation start (index + 1) (some form) (ended || ends) rest

/-- The provisional sentences of the words of a paragraph: spans that cover the words in
order. `isAbbreviation` says whether a form in lower case is an abbreviation. -/
def sentences (isAbbreviation : String → Bool) (words : List Word) : List Span :=
  sentencesFrom isAbbreviation 0 0 none false (words.map (·.form))

end Baroco.Source
