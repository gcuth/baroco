import Baroco.Source.Bytes

/-!
# Tokenizer

The tokenizer cuts a text into pieces. A piece is a run of whitespace or a
token. The rules are those of the specification, section 7.2:

1. Whitespace separates tokens.
2. A word token is a run of letters and digits. An apostrophe or a hyphen
   between two word characters joins. A full stop or a comma between two digits
   joins.
3. Each other character is a token by itself, except that a run of `-` or of
   `.` is one token.
4. A token is one word, or two words if it ends in a listed clitic.
5. A hyphenated compound stays whole.

One local rule, `continues`, says whether a character belongs to the piece of
the character before it. The pieces are the maximal runs under that rule, so
the tokenizer only groups characters: it does not drop or change a character.

The rules follow `LangLib/Token.lean` of StoryLangLib (MIT licence; see
`LICENSES/StoryLangLib.txt`). This implementation is total and adds byte
offsets.
-/

namespace Baroco.Source

/--
Does the character `cur` belong to the piece of the character `prev` before it?

`before` is the character before `prev`, and `next` is the character after `cur`.
A joining character (an apostrophe, a hyphen, a decimal mark) belongs to the
word on its left only if a word continues on its right, so the rule reads one
character on each side.
-/
def continues (before : Option Char) (prev cur : Char) (next : Option Char) : Bool :=
  -- a run of whitespace
  (isSpace prev && isSpace cur) ||
  -- a run of letters and digits
  (isWordChar prev && isWordChar cur) ||
  -- an apostrophe or a hyphen between two word characters: its left side, then its right side
  (isWordChar prev && (isApostrophe cur || isHyphen cur) && next.any isWordChar) ||
  ((isApostrophe prev || isHyphen prev) && isWordChar cur && before.any isWordChar) ||
  -- a full stop or a comma between two digits: its left side, then its right side
  (prev.isDigit && isDecimalMark cur && next.any Char.isDigit) ||
  (isDecimalMark prev && cur.isDigit && before.any Char.isDigit) ||
  -- a run of `-` or a run of `.`
  (prev == '-' && cur == '-') || (prev == '.' && cur == '.')

/--
The pieces of a text from the character `prev` on.

`before` is the character before `prev`. `open` holds the earlier characters of
the piece of `prev`, last character first.
-/
def piecesFrom (before : Option Char) (prev : Char) («open» : List Char) :
    List Char → List (List Char)
  | [] => [(prev :: «open»).reverse]
  | cur :: rest =>
    if continues before prev cur rest.head? then
      piecesFrom (some prev) cur (prev :: «open») rest
    else
      (prev :: «open»).reverse :: piecesFrom (some prev) cur [] rest

/-- The pieces of a text, in order. Each piece is a run of whitespace or a token. -/
def pieces : List Char → List (List Char)
  | [] => []
  | first :: rest => piecesFrom none first [] rest

/-- Is `piece` a run of whitespace? A piece is whitespace if its first character is. -/
def isSpacePiece (piece : List Char) : Bool := piece.head?.any isSpace

/-- A token: a piece that is not whitespace, with its position in the text. -/
structure Token where
  /-- The number of the token in its text. The first token has the number 0. -/
  index : Nat
  /-- The characters of the token. A check reads them as a list: the kernel of Lean reads a
  list of characters faster than a string. -/
  chars : List Char
  /-- The byte offset of the first byte of the token. -/
  start : Nat
  /-- The byte offset after the last byte of the token. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- The characters of a token as a string, for a text. -/
def Token.form (token : Token) : String := String.ofList token.chars

/-- The tokens of `pieces`, where the first piece starts at the byte offset `offset`
and the first token gets the number `index`. -/
def tokensFrom (index offset : Nat) : List (List Char) → List Token
  | [] => []
  | piece :: rest =>
    let stop := offset + byteLength piece
    if isSpacePiece piece then tokensFrom index stop rest
    else { index, chars := piece, start := offset, stop } :: tokensFrom (index + 1) stop rest

/-- The tokens of a text, with byte offsets from the start of the text. -/
def tokenize (text : List Char) : List Token := tokensFrom 0 0 (pieces text)

/-! ## Words

A token is one word. A token that ends in a listed clitic is two words, and
`cannot` is `can` and `not`. The list is closed.
-/

/-- The clitics that are words of their own at the end of a token, in lower case with the
typewriter apostrophe. -/
def clitics : List (List Char) :=
  [['n', '\'', 't'], ['\'', 's'], ['\'', 'r', 'e'], ['\'', 'v', 'e'], ['\'', 'l', 'l'],
   ['\'', 'd'], ['\'', 'm']]

/-- The character that word lists use for `c`: an ASCII letter in lower case, the typewriter
apostrophe for each apostrophe, and the hyphen-minus for each hyphen. -/
def foldChar (c : Char) : Char :=
  if isApostrophe c then '\'' else if isHyphen c then '-' else c.toLower

/--
The key of a form: the form as a word list writes it.

A word list, such as a class of the lexicon, writes a form with ASCII letters
in lower case, with the typewriter apostrophe and with the hyphen-minus. Two
forms with one key are one word for a word list. A letter outside ASCII keeps
its case.

A form of one character keeps its character: a right single quotation mark or
a hyphen that stands alone is a mark of its own. The tokenizer joins an
apostrophe or a hyphen to a word only between two word characters, so each
longer form with one of them is a word or a clitic.

`keyChars` gives the characters of the key for the characters of a form.
-/
def keyChars : List Char → List Char
  | [c] => [c.toLower]
  | chars => chars.map foldChar

/-- The key of a form, as a string (`keyChars`). -/
def formKey (form : String) : String := String.ofList (keyChars form.toList)

/--
The number of some characters: the characters as the digits of a number. Two
lists of characters have one number only if they are one list.

A check compares two keys by their numbers, and not as strings. The compiled
code gives the same answer for both. The kernel of Lean, which evaluates the
checks of a certificate, compares two numbers fast, and it must encode a
string in UTF-8 before it can compare it (the specification, section 16).
-/
def codeOf (chars : List Char) : Nat :=
  chars.foldl (fun code c => code * 0x110001 + (c.toNat + 1)) 0

/-- The number of a key that is given as a string, such as a member of a class of the
lexicon. -/
def codeOfKey (key : String) : Nat := codeOf key.toList

/-- The number of the key of a form. -/
def keyCode (form : String) : Nat := codeOf (keyChars form.toList)

/--
The number of characters at the end of a token that are a word of their own, or 0 if the
token is one word.

The part before a clitic is not empty.
-/
def cliticLength (token : List Char) : Nat :=
  let folded := token.map foldChar
  if folded == ['c', 'a', 'n', 'n', 'o', 't'] then 3
  else match clitics.find? fun clitic => clitic.isSuffixOf folded && clitic.length < token.length with
    | some clitic => clitic.length
    | none => 0

/-- A word: a token, or one of the two parts of a token that ends in a clitic. -/
structure Word where
  /-- The number of the word in its text. The first word has the number 0. -/
  index : Nat
  /-- The number of the token that holds the word. -/
  token : Nat
  /-- The characters of the word. A check reads them as a list: the kernel of Lean reads a
  list of characters faster than a string. -/
  chars : List Char
  /-- The byte offset of the first byte of the word. -/
  start : Nat
  /-- The byte offset after the last byte of the word. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- The characters of a word as a string, for a text. -/
def Word.form (word : Word) : String := String.ofList word.chars

/-- The key of the form of a word. -/
def Word.key (word : Word) : String := String.ofList (keyChars word.chars)

/-- The number of the key of a word (`codeOf`). -/
def Word.code (word : Word) : Nat := codeOf (keyChars word.chars)

/-- Is the word the mark `mark`, such as a full stop: has it this one character? -/
def Word.isMark (word : Word) (mark : Char) : Bool := word.chars == [mark]

/-- The words of `tokens`, where the first word gets the number `index`. -/
def wordsFrom (index : Nat) : List Token → List Word
  | [] => []
  | token :: rest =>
    let chars := token.chars
    let tail := cliticLength chars
    if tail = 0 then
      { index, token := token.index, chars, start := token.start, stop := token.stop } ::
        wordsFrom (index + 1) rest
    else
      let stem := chars.take (chars.length - tail)
      let cut := token.start + byteLength stem
      { index, token := token.index, chars := stem, start := token.start, stop := cut } ::
      { index := index + 1, token := token.index, chars := chars.drop (chars.length - tail)
        start := cut, stop := token.stop } ::
        wordsFrom (index + 2) rest

/-- The words of the tokens of a text, in order. -/
def words (tokens : List Token) : List Word := wordsFrom 0 tokens

/-- Does the word have a letter or a digit? A punctuation mark does not. -/
def Word.isLexical (word : Word) : Bool := word.chars.any isWordChar

/-- The number of words that have a letter or a digit. This is the word count of a text. -/
def wordCount (words : List Word) : Nat := (words.filter Word.isLexical).length

/-! ## Theorems

The tokenizer only groups characters (`pieces_flatten`), the tokens are the
pieces that are not whitespace (`tokenize_forms`), and each token is at its
byte offsets in the text (`tokenize_slice`).
-/

/-- The pieces from a character on, joined, are the open piece, the character and the rest. -/
theorem piecesFrom_flatten (before : Option Char) (prev : Char) («open» rest : List Char) :
    (piecesFrom before prev «open» rest).flatten = «open».reverse ++ prev :: rest := by
  induction rest generalizing before prev «open» with
  | nil => simp [piecesFrom]
  | cons cur rest ih =>
    simp only [piecesFrom]
    split <;> simp [ih]

/--
**Round trip.** The pieces of a text, joined, are the text.

A piece is a token or the whitespace before a token, so this is the statement
that the tokens, each with the whitespace before it, give the text again.
-/
theorem pieces_flatten (text : List Char) : (pieces text).flatten = text := by
  cases text with
  | nil => rfl
  | cons first rest => simp [pieces, piecesFrom_flatten]

/-- The forms of the tokens of some pieces are the pieces that are not whitespace. -/
theorem tokensFrom_forms (index offset : Nat) (ps : List (List Char)) :
    (tokensFrom index offset ps).map (·.chars) = ps.filter (!isSpacePiece ·) := by
  induction ps generalizing index offset with
  | nil => rfl
  | cons piece rest ih =>
    simp only [tokensFrom]
    split <;> simp_all

/-- **Tokens.** The forms of the tokens of a text are its pieces that are not whitespace. -/
theorem tokenize_forms (text : List Char) :
    (tokenize text).map (·.chars) = (pieces text).filter (!isSpacePiece ·) :=
  tokensFrom_forms 0 0 (pieces text)

/-- Each token of the pieces `ps` that follow the text `pre` is at its byte offsets in the
whole text. -/
theorem tokensFrom_slice (index : Nat) (pre : List Char) (ps : List (List Char)) :
    ∀ token ∈ tokensFrom index (byteLength pre) ps,
      slice (pre ++ ps.flatten) token.start token.stop = some token.chars := by
  induction ps generalizing index pre with
  | nil => simp [tokensFrom]
  | cons piece rest ih =>
    intro token member
    simp only [tokensFrom] at member
    split at member
    · rw [← byteLength_append] at member
      simpa [List.append_assoc] using ih index (pre ++ piece) token member
    · cases List.mem_cons.mp member with
      | inl here =>
        subst here
        simpa [List.append_assoc] using slice_append pre piece rest.flatten
      | inr later =>
        rw [← byteLength_append] at later
        simpa [List.append_assoc] using ih (index + 1) (pre ++ piece) token later

/-- **Offsets.** Each token of a text is the slice of the text at the byte offsets of the
token. -/
theorem tokenize_slice (text : List Char) :
    ∀ token ∈ tokenize text, slice text token.start token.stop = some token.chars := by
  intro token member
  simpa [pieces_flatten] using tokensFrom_slice 0 [] (pieces text) token member

end Baroco.Source
