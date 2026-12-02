/-!
# Characters and bytes

The classes of characters that the tokenizer uses, and the length of text in
UTF-8 bytes.

Lean core has no tables of Unicode properties. Outside ASCII, a character is a
word character unless it is whitespace or lies in one of the ranges of
`symbolRanges`. The ranges are blocks of punctuation and symbols. This choice
is part of the definition of a word.

Text on the checking path is a `List Char`. The kernel evaluates functions on
lists of characters quickly, and functions on a long `String` slowly.
-/

namespace Baroco.Source

/-- Is `n` between `low` and `high`, with both ends included? -/
private def within (low high n : Nat) : Bool := low ≤ n && n ≤ high

/-- Is `c` a whitespace character? These are the characters with the Unicode property White_Space. -/
def isSpace (c : Char) : Bool :=
  let n := c.toNat
  within 0x9 0xD n || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  within 0x2000 0x200A n || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
  n == 0x3000

/--
The ranges of code points outside ASCII that are punctuation or symbols.

Each end is included. A whitespace character in a range is whitespace, not a symbol.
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

/-- Is `c` a punctuation character or a symbol outside ASCII? -/
def isSymbol (c : Char) : Bool :=
  let n := c.toNat
  !isSpace c && symbolRanges.any fun (low, high) => within low high n

/-- Is `c` a letter or a digit? A run of such characters is a word token. -/
def isWordChar (c : Char) : Bool :=
  c.isAlphanum || (c.toNat ≥ 0x80 && !isSpace c && !isSymbol c)

/-- Is `c` an apostrophe: the typewriter apostrophe or the right single quotation mark? -/
def isApostrophe (c : Char) : Bool := c == '\'' || c.toNat == 0x2019

/-- Is `c` a hyphen: the hyphen-minus, the hyphen or the non-breaking hyphen? -/
def isHyphen (c : Char) : Bool := c == '-' || c.toNat == 0x2010 || c.toNat == 0x2011

/-- Is `c` a full stop or a comma? Between two digits, such a character is part of the number. -/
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

end Baroco.Source
