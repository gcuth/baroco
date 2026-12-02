/-!
# SHA-256

Each layer record carries the SHA-256 of the text that it describes. The
server compares these stamps to find a layer that is stale.

A stamp is not part of a verdict, so this module is in the wire layer. The
tests compare the function with the reference implementation in Python.
-/

namespace Baroco.Wire

namespace Sha256

/-- The round constants: the first 32 bits of the fractional parts of the cube roots of the
first 64 primes. -/
private def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial state: the first 32 bits of the fractional parts of the square roots of the
first 8 primes. -/
private def initialState : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- `word` with its bits moved `count` places to the right; the bits that leave on the right
enter on the left. -/
private def rotateRight (word count : UInt32) : UInt32 :=
  (word >>> count) ||| (word <<< (32 - count))

/-- The message with its padding: one `1` bit, `0` bits, and the length of the message in
bits as 8 bytes. The length of the result is a multiple of 64 bytes. -/
private def pad (message : ByteArray) : ByteArray := Id.run do
  let bits := message.size * 8
  let mut padded := message.push 0x80
  while padded.size % 64 != 56 do
    padded := padded.push 0
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    padded := padded.push (UInt8.ofNat (bits >>> shift))
  return padded

/-- The 64 words of the message schedule for the block of 64 bytes at the offset `offset`. -/
private def schedule (padded : ByteArray) (offset : Nat) : Array UInt32 := Id.run do
  let mut words : Array UInt32 := Array.emptyWithCapacity 64
  for index in [0:16] do
    let at_ := offset + 4 * index
    words := words.push <|
      (padded[at_]!.toUInt32 <<< 24) ||| (padded[at_ + 1]!.toUInt32 <<< 16) |||
      (padded[at_ + 2]!.toUInt32 <<< 8) ||| padded[at_ + 3]!.toUInt32
  for index in [16:64] do
    let early := words[index - 15]!
    let late := words[index - 2]!
    let small0 := rotateRight early 7 ^^^ rotateRight early 18 ^^^ (early >>> 3)
    let small1 := rotateRight late 17 ^^^ rotateRight late 19 ^^^ (late >>> 10)
    words := words.push (words[index - 16]! + small0 + words[index - 7]! + small1)
  return words

/-- The state after the block of 64 bytes at the offset `offset`. -/
private def compress (state : Array UInt32) (padded : ByteArray) (offset : Nat) : Array UInt32 :=
  Id.run do
    let words := schedule padded offset
    let mut a := state[0]!
    let mut b := state[1]!
    let mut c := state[2]!
    let mut d := state[3]!
    let mut e := state[4]!
    let mut f := state[5]!
    let mut g := state[6]!
    let mut h := state[7]!
    for index in [0:64] do
      let big1 := rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25
      let choice := (e &&& f) ^^^ (~~~e &&& g)
      let first := h + big1 + choice + roundConstants[index]! + words[index]!
      let big0 := rotateRight a 2 ^^^ rotateRight a 13 ^^^ rotateRight a 22
      let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let second := big0 + majority
      h := g
      g := f
      f := e
      e := d + first
      d := c
      c := b
      b := a
      a := first + second
    return #[state[0]! + a, state[1]! + b, state[2]! + c, state[3]! + d,
             state[4]! + e, state[5]! + f, state[6]! + g, state[7]! + h]

/-- The hash of a message: 8 words of 32 bits. -/
def digest (message : ByteArray) : Array UInt32 := Id.run do
  let padded := pad message
  let mut state := initialState
  for block in [0:padded.size / 64] do
    state := compress state padded (64 * block)
  return state

/-- The 8 hexadecimal digits of a word, in lower case. -/
def hexWord (word : UInt32) : String :=
  let digit (shift : UInt32) : Char := Nat.digitChar ((word >>> shift) &&& 0xf).toNat
  String.ofList ([28, 24, 20, 16, 12, 8, 4, 0].map digit)

end Sha256

/-- The SHA-256 of the UTF-8 bytes of a text, in lower-case hexadecimal. -/
def sha256 (text : String) : String :=
  String.join ((Sha256.digest text.toUTF8).toList.map Sha256.hexWord)

/-- The SHA-256 of the UTF-8 bytes of a list of characters, in lower-case hexadecimal. -/
def sha256Chars (text : List Char) : String := sha256 (String.ofList text)

end Baroco.Wire
