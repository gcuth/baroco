import Baroco.Oblig.Gen
import Baroco.State.Render
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Profile
import Baroco.Wire.Reading
import Baroco.Wire.State

/-!
# The `reader_state` subcommand

`reader_state` returns a reader's state after one unit of a reading: what the reader holds at
that place in the text, assuming the reader takes the text as the reading says. The request
names the reading's reader in `reader` and the unit in `at`, and carries a profile document in
`profile`.

The response contains the state after the unit, what the unit added to it, and what the unit
removed from it: the suppositions that ended before the unit, the questions it answers, the
promises it keeps, and the objections it replies to. Each commitment says whether the profile
accepts the sort of its ground as support.

Only units in the part of the reading that is current for the text count. A malformed reading
has no state.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.State

/-- Rejection for a request that names a unit missing from the current part of a reading.
`stale` lists the paragraphs for which the reading is stale, and `last` is the reading's last
unit in text order. -/
private def unknownUnit (reader unit : String) (stale : List ParaId) (last : Option String) :
    Wire.Rejection :=
  let names := ", ".intercalate (stale.map (·.toString))
  let missing :=
    if stale.isEmpty then s!"The reading of the reader \"{reader}\" has no unit \"{unit}\"."
    else
      s!"The reading of the reader \"{reader}\" has no unit \"{unit}\" in a paragraph for " ++
      s!"which it is current. It is stale for the paragraph{if stale.length == 1 then "" else "s"} " ++
      s!"{names}."
  ⟨"unknown-unit", missing ++ match last with
    | some id =>
      s!" The last unit of the reading is \"{id}\": give it for the state at the end of the text."
    | none => " The reading has no unit: send its units with reading_put."⟩

/-- The `reader_state` subcommand. -/
def readerState : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    (["lexicon", "syntax", "readings", "reader", "profile", "at"] ++ Wire.documentFields)
  let document ← fields.document
  let lexicon ← fields.lexicon
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let blocks := document.blocks
  let current := Wire.currentReadings blocks (← fields.readings)
  let reader ← fields.required "reader"
  let profile ← fields.profile
  let unit ← (← fields.required "at").id
  let (reading, stale) ← reader.readingOf blocks current
  let doc := Doc.of blocks lexicon (Wire.parsesOf layer)
  let frame : Frame :=
    { reading, obligations := (Oblig.asked doc).obligations, order := blocks.map (·.id) }
  let states := trace frame
  let found ← match reading.units.find? (·.id == unit) with
    | some found => pure found
    | none => throw (unknownUnit reading.reader.id unit stale (states.getLast?.map (·.1)))
  let before := ((states.takeWhile (·.1 != unit)).getLast?.map (·.2)).getD {}
  let after := (states.lookup unit).getD {}
  let added := after.without before
  let removed := before.without after
  let grounds :=
    if profile.grounds.isEmpty then "accepts no ground"
    else s!"accepts: {", ".intercalate profile.grounds}"
  let lines :=
    [s!"State after the unit {unit} of the reading of {reading.reader.id}: " ++
       s!"{placeText blocks found.place} ({found.force.name}, {found.holder.name}).",
     s!"Profile: {profile.name} ({grounds})."] ++
    changeLines "Added by the unit" blocks frame profile added ++
    changeLines "Removed by the unit" blocks frame profile removed ++
    stateLines blocks frame profile after
  pure <| Json.mkObj
    [("reader", (reading.reader.id : Json)),
     ("profile", profile.name),
     ("at", unit),
     ("para", found.place.para.toString),
     ("span", Json.arr #[found.place.span.start, found.place.span.stop]),
     ("quote", ((Report.quote blocks found.place).getD "" : String)),
     ("state", Wire.stateJson profile after),
     ("added", Wire.stateJson profile added),
     ("removed", Wire.stateJson profile removed),
     ("text", ("\n".intercalate lines : String))]

end Baroco.Command
