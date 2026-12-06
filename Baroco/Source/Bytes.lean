/-!
# Characters and bytes

The character classes that the tokenizer uses, and the length of text in UTF-8
bytes.

Lean core has no Unicode property tables. Outside ASCII, a character is a word
character unless it is whitespace or falls in one of the ranges in
`symbolRanges`, which are blocks of punctuation and symbols. This choice is part
of the definition of a word.

Text on the checking path is a `List Char`, because the kernel evaluates
functions on character lists quickly and functions on a long `String` slowly.
-/

namespace Baroco.Source

/-- Whether `n` lies between `low` and `high`, both included. -/
private def within (low high n : Nat) : Bool := low ≤ n && n ≤ high

/-- Whether `c` is a whitespace character, that is, has the Unicode property White_Space. -/
def isSpace (c : Char) : Bool :=
  let n := c.toNat
  within 0x9 0xD n || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  within 0x2000 0x200A n || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
  n == 0x3000

/--
Ranges of non-ASCII code points that count as punctuation or symbols.

Both ends of a range are included. A whitespace character inside a range counts as
whitespace, not as a symbol.
-/
def symbolRanges : List (Nat × Nat) :=
  [(0xA1, 0xA9),       -- Latin-1 punctuation and symbols, without the ordinal indicator ª
   (0xAB, 0xB4),       -- from « to ´, with the soft hyphen
   (0xB6, 0xB9),       -- from ¶ to ¹, without the micro sign µ
   (0xBB, 0xBF),       -- from » to ¿, without the ordinal indicator º
   (0xD7, 0xD7),       -- multiplication sign
   (0xF7, 0xF7),       -- division sign
   (0x2000, 0x206F),   -- general punctuation: dashes, quotation marks, bullets, invisible marks
   (0x2070, 0x2BFF),   -- superscripts, currency, letterlike symbols, arrows, operators, shapes
   (0x2E00, 0x2E7F),   -- supplemental punctuation
   (0x3000, 0x303F),   -- CJK symbols and punctuation
   (0xFE00, 0xFE0F),   -- variation selectors
   (0xFEFF, 0xFEFF),   -- byte order mark
   (0xFFF0, 0xFFFF),   -- specials, with the replacement character
   (0x1F000, 0x1FAFF)] -- pictographs and emoji

/-- Whether `c` is a non-ASCII punctuation character or symbol. -/
def isSymbol (c : Char) : Bool :=
  let n := c.toNat
  !isSpace c && symbolRanges.any fun (low, high) => within low high n

/-- Whether `c` is a letter or a digit. A run of such characters is a word token. -/
def isWordChar (c : Char) : Bool :=
  c.isAlphanum || (c.toNat ≥ 0x80 && !isSpace c && !isSymbol c)

/-- Splits characters at every `separator`. `part` holds the current part so far, last
character first. -/
private def splitFrom (separator : Char) (part : List Char) : List Char → List (List Char)
  | [] => [part.reverse]
  | c :: rest =>
    if c == separator then part.reverse :: splitFrom separator [] rest
    else splitFrom separator (c :: part) rest

/-- Splits a text at every `separator`. A text without a separator is one part, and two
adjacent separators produce an empty part. Unlike `String.splitOn`, this function can be
evaluated by the kernel. -/
def splitAt (separator : Char) (text : List Char) : List (List Char) :=
  splitFrom separator [] text

/-- Reads digits as a number in base 10. The result has a meaning only if every character is a
digit; every caller passes digits only or rejects other input. Unlike `String.toNat?`, this
function can be evaluated by the kernel. -/
def numberOf (digits : List Char) : Nat :=
  digits.foldl (fun number digit => number * 10 + (digit.toNat - '0'.toNat)) 0

/-- Whether `c` is an apostrophe: the typewriter apostrophe or the right single quotation
mark. -/
def isApostrophe (c : Char) : Bool := c == '\'' || c.toNat == 0x2019

/-- Whether `c` is a hyphen: the hyphen-minus, the hyphen or the non-breaking hyphen. -/
def isHyphen (c : Char) : Bool := c == '-' || c.toNat == 0x2010 || c.toNat == 0x2011

/-- Whether `c` is a full stop or a comma. Between two digits, such a character belongs to the
number. -/
def isDecimalMark (c : Char) : Bool := c == '.' || c == ','

/-- The length of `text` in UTF-8 bytes. -/
def byteLength : List Char → Nat
  | [] => 0
  | c :: rest => c.utf8Size + byteLength rest

/-- The byte length of two texts together is the sum of their byte lengths. -/
theorem byteLength_append (a b : List Char) :
    byteLength (a ++ b) = byteLength a + byteLength b := by
  induction a with
  | nil => simp [byteLength]
  | cons c rest ih => simp [byteLength, ih, Nat.add_assoc]

/-- Drops the first `count` bytes of a text. Returns `none` if the text is shorter or the cut
falls inside a character. -/
def dropBytes (count : Nat) : List Char → Option (List Char)
  | [] => if count = 0 then some [] else none
  | c :: rest =>
    if count = 0 then some (c :: rest)
    else if c.utf8Size ≤ count then dropBytes (count - c.utf8Size) rest
    else none

/-- Takes the first `count` bytes of a text. Returns `none` if the text is shorter or the cut
falls inside a character. -/
def takeBytes (count : Nat) : List Char → Option (List Char)
  | [] => if count = 0 then some [] else none
  | c :: rest =>
    if count = 0 then some []
    else if c.utf8Size ≤ count then (takeBytes (count - c.utf8Size) rest).map (c :: ·)
    else none

/-- The characters of a text between byte offsets `start` and `stop`. Returns `none` if either
offset lies outside the text or inside a character, or if `stop` comes before `start`. -/
def slice (text : List Char) (start stop : Nat) : Option (List Char) :=
  if start ≤ stop then (dropBytes start text).bind (takeBytes (stop - start)) else none

/-- Dropping zero bytes leaves the text unchanged. -/
theorem dropBytes_zero (text : List Char) : dropBytes 0 text = some text := by
  cases text <;> simp [dropBytes]

/-- Dropping the byte length of `a` from `a ++ b` leaves `b`. -/
theorem dropBytes_append (a b : List Char) : dropBytes (byteLength a) (a ++ b) = some b := by
  induction a with
  | nil => simp [byteLength, dropBytes_zero]
  | cons c rest ih =>
    have notZero : c.utf8Size ≠ 0 := Nat.pos_iff_ne_zero.mp c.utf8Size_pos
    simp [byteLength, dropBytes, notZero, ih]

/-- Taking the byte length of `a` from `a ++ b` returns `a`. -/
theorem takeBytes_append (a b : List Char) : takeBytes (byteLength a) (a ++ b) = some a := by
  induction a with
  | nil => cases b <;> simp [byteLength, takeBytes]
  | cons c rest ih =>
    have notZero : c.utf8Size ≠ 0 := Nat.pos_iff_ne_zero.mp c.utf8Size_pos
    simp [byteLength, takeBytes, notZero, ih]

/-- Slicing `a ++ b ++ c` at the byte offsets that bound `b` returns `b`. -/
theorem slice_append (a b c : List Char) :
    slice (a ++ b ++ c) (byteLength a) (byteLength a + byteLength b) = some b := by
  simp [slice, List.append_assoc, dropBytes_append, takeBytes_append]

end Baroco.Source
