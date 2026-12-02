import Baroco.Source.Nfc

/-!
# Tests for `Baroco.Source.Nfc`

The escapes of these tests are code points: `\u0301` is the combining acute
accent, and `\u00e9` is the letter `é` in one character.
-/

namespace BarocoTest.Source.Nfc

open Baroco.Source

/-- The character with the code point `code`. -/
def char (code : Nat) : Char := Char.ofNat code

/-! ## The tables -/

#guard NfcData.unicodeVersion = "14.0.0" && NfcData.firstCodePoint = 0x300
-- The ranges of each table are in order, and no two of them overlap.
#guard (NfcData.combiningClasses.zip (NfcData.combiningClasses.drop 1)).all fun
  ((first, last, value), (next, _, _)) => first ≤ last && last < next && value != 0
#guard [NfcData.never, NfcData.maybe].all fun table =>
  (table.zip (table.drop 1)).all fun ((first, last), (next, _)) => first ≤ last && last < next
-- The classes of some characters: the acute accent, the dot below, the cedilla, a letter.
#guard [0x301, 0x323, 0x327, 0x41, 0xE9].map (fun code => combiningClass (char code)) =
  [230, 220, 202, 0, 0]
-- The last character of a table has its class, and the character after it has none.
#guard combiningClass (char 0x36F) = 230 && combiningClass (char 0x370) = 0

/-! ## A text in NFC -/

#guard nfcCheck "".toList = .yes
#guard nfcCheck "A plain text of ASCII characters.".toList = .yes
-- Letters with accents in one character, a dash, quotation marks and an emoji.
#guard nfcCheck ("Na\u00efve caf\u00e9 \u2014 \u201cyes\u201d ".toList ++ [char 0x1F600]) = .yes
-- A Hangul syllable in one character.
#guard nfcCheck "\ud55c".toList = .yes
-- A combining character that combines with no character: the overline.
#guard nfcCheck "x\u0305".toList = .yes

/-! ## A text that is possibly not in NFC -/

-- The letter `e` and the combining acute accent: the accent can combine.
#guard nfcCheck "cafe\u0301".toList = .maybe 4 (char 0x301)
-- The check does not know that `x` and the accent make no character of NFC.
#guard nfcCheck "x\u0301".toList = .maybe 1 (char 0x301)
-- The first such character is the result, and the offset is in bytes.
#guard nfcCheck "\u00e9 a\u0308 o\u0301".toList = .maybe 4 (char 0x308)
-- Two combining characters in canonical order: the dot below (220), then the acute (230).
#guard nfcCheck "a\u0323\u0301".toList = .maybe 1 (char 0x323)
-- Hangul jamo that can make a syllable.
#guard nfcCheck "\u1112\u1161\u11ab".toList = .maybe 3 (char 0x1161)

/-! ## A text that is not in NFC -/

-- The angstrom sign and the ohm sign: NFC has a letter in their place.
#guard nfcCheck "2 \u212b".toList = .no 2 (char 0x212B)
#guard nfcCheck "\u2126".toList = .no 0 (char 0x2126)
-- The combining grave tone mark, and a CJK compatibility ideograph.
#guard nfcCheck "a\u0340".toList = .no 1 (char 0x340)
#guard nfcCheck "\uf900".toList = .no 0 (char 0xF900)
-- Two combining characters that are not in canonical order: the acute, then the dot below.
#guard nfcCheck "a\u0301\u0323".toList = .no 3 (char 0x323)
-- "No" is the result also after a character that can combine.
#guard nfcCheck "e\u0301 \u212b".toList = .no 4 (char 0x212B)
-- A character with the class 0 between two combining characters starts the order again.
#guard nfcCheck "a\u0301b\u0323".toList = .maybe 1 (char 0x301)

/-! ## The kernel evaluates the check -/

example : nfcCheck "cafe\u0301".toList = .maybe 4 (Char.ofNat 0x301) := by decide +kernel

example : nfcCheck "caf\u00e9".toList = .yes := by decide +kernel

end BarocoTest.Source.Nfc
