import Baroco.Wire.Decode
import Baroco.Wire.Envelope

/-!
# Reading a request

A subcommand reads its request with the decoders of `Baroco.Wire.Decode`. A
fault of the form of a request is a rejection with the code `bad-request`.
-/

namespace Baroco.Wire

/-- A rejection for a request that has the right schema id and the wrong content. -/
def badRequest (message : String) : Rejection := ⟨"bad-request", message⟩

/-- The result of a decoder, as the result of a subcommand. -/
def fromRequest {α : Type} (decoded : Decoded α) : Except Rejection α :=
  decoded.mapError badRequest

end Baroco.Wire
