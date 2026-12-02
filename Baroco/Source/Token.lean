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
  /-- The characters of the token. -/
  form : String
  /-- The byte offset of the first byte of the token. -/
  start : Nat
  /-- The byte offset after the last byte of the token. -/
  stop : Nat
  deriving DecidableEq, Repr

/-- The tokens of `pieces`, where the first piece starts at the byte offset `offset`
and the first token gets the number `index`. -/
def tokensFrom (index offset : Nat) : List (List Char) → List Token
  | [] => []
  | piece :: rest =>
    let stop := offset + byteLength piece
    if isSpacePiece piece then tokensFrom index stop rest
    else { index, form := String.ofList piece, start := offset, stop } ::
      tokensFrom (index + 1) stop rest

/-- The tokens of a text, with byte offsets from the start of the text. -/
def tokenize (text : List Char) : List Token := tokensFrom 0 0 (pieces text)

end Baroco.Source
