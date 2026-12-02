import Baroco.Source.Bytes

/-!
# Tests for `Baroco.Source.Bytes`
-/

namespace BarocoTest.Source.Bytes

open Baroco.Source

/-- The character with the code point `n`. -/
def ch (n : Nat) : Char := Char.ofNat n

/-! ## Whitespace -/

#guard [' ', '\t', '\n', '\r'].all isSpace
-- No-break space, thin space, narrow no-break space, line separator, ideographic space.
#guard [0xA0, 0x2009, 0x202F, 0x2028, 0x3000].all (isSpace <| ch ·)
#guard !['a', '-', '.', '0', 'é'].any isSpace
-- A zero-width space and a byte order mark are not whitespace: they are symbols.
#guard ![0x200B, 0xFEFF].any (isSpace <| ch ·)

/-! ## Symbols: characters outside ASCII that are not letters -/

#guard ['“', '”', '‘', '’', '—', '–', '…', '•', '→', '€', '§', '¶', '«', '»', '×'].all isSymbol
-- Zero-width space, byte order mark, replacement character, an emoji, a variation selector.
#guard [0x200B, 0xFEFF, 0xFFFD, 0x1F600, 0xFE0F].all (isSymbol <| ch ·)
#guard !['é', 'ß', 'λ', 'Ж', '中', 'ª', 'µ', 'º'].any isSymbol
-- A combining accent belongs to the letter before it.
#guard !isSymbol (ch 0x301)
-- No ASCII character and no whitespace character is in this class.
#guard !['-', '.', '\'', '"', '*', 'a', '7', ' '].any isSymbol
#guard !isSymbol (ch 0xA0) && !isSymbol (ch 0x2009) && !isSymbol (ch 0x3000)

/-! ## Word characters -/

#guard ['a', 'Z', '7', 'é', 'ß', 'λ', 'Ж', '中'].all isWordChar
#guard isWordChar (ch 0x301)
#guard ![' ', '\n', '-', '.', ',', '\'', '_', '*', '’', '—', '…', '→'].any isWordChar
#guard !isWordChar (ch 0xA0) && !isWordChar (ch 0x200B)

/-! ## Apostrophes, hyphens and decimal marks -/

#guard isApostrophe '\'' && isApostrophe '’' && !isApostrophe '‘' && !isApostrophe '`'
-- The hyphen-minus, the hyphen and the non-breaking hyphen join; a dash does not.
#guard isHyphen '-' && isHyphen (ch 0x2010) && isHyphen (ch 0x2011)
#guard !isHyphen '–' && !isHyphen '—' && !isHyphen '_'
#guard isDecimalMark '.' && isDecimalMark ',' && !isDecimalMark ';' && !isDecimalMark '\''

/-! ## Byte lengths -/

#guard byteLength [] = 0
-- One, two, three and four bytes.
#guard byteLength ['a', 'é', '€', ch 0x1F600] = 10
#guard byteLength "Every event".toList = 11
#guard byteLength "naïve".toList = "naïve".utf8ByteSize

/-! ## The kernel evaluates these functions -/

example : isSpace ' ' = true := by decide
example : isSymbol '—' = true := by decide
example : isWordChar 'é' = true := by decide
example : isWordChar '’' = false := by decide
example : byteLength ['a', 'é', '€'] = 6 := by decide

end BarocoTest.Source.Bytes
