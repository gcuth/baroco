import Baroco.Wire.Sha256

/-!
# Tests for `Baroco.Wire.Sha256`

The expected values are from the reference implementation in Python (`hashlib`).
-/

namespace BarocoTest.Wire.Sha256

open Baroco.Wire

/-- The text of `count` letters `a`. -/
def letters (count : Nat) : String := String.ofList (List.replicate count 'a')

-- The test vectors of the standard.
#guard sha256 "" = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256 "abc" = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

-- Text of this project, with characters outside ASCII.
#guard sha256 "Every event has a cause." =
  "9b9f6aa0ad46a9c212055eb1bcbd25ddaf50833d5edb44ff8404943a2e1f2bed"
#guard sha256 "naïve café — €5" =
  "62f57fa4a74faad89a582c972e0a50fc632c9c529110cf46ee5f78f84293bc26"

-- Lengths on each side of a block boundary and of the padding boundary.
#guard sha256 (letters 55) = "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard sha256 (letters 56) = "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard sha256 (letters 63) = "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"
#guard sha256 (letters 64) = "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"
#guard sha256 (letters 65) = "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"
#guard sha256 (letters 119) = "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"
#guard sha256 (letters 120) = "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c"
#guard sha256 (letters 1000) = "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"

-- The hash of a list of characters is the hash of the same text.
#guard sha256Chars "naïve café — €5".toList = sha256 "naïve café — €5"

end BarocoTest.Wire.Sha256
