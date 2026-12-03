import Baroco.Oblig.Gen
import Baroco.Style.Rule

/-!
# Detectors that need a reading

Some rules of the specification, appendix A, find what only a reader can
say: that nobody put a denied claim forward, for example. A detector of this
module reads the view of a reader (`Doc.readBy`): the document with the
reading of this reader. It gives no hit for a document with no reading.

`STY-S01`, denial then correction. The text denies a claim, and then gives
the claim that it holds: `It is not a bug, but a feature.` The obligations
of the kind `NEGC` are these places (`Baroco.Oblig.Gen`), so the rule and
the kind have one definition of the pattern. The answer of the reader says
whether a unit of the text puts the denied claim forward. If no unit does,
the text argues against nobody, and the hit is a ban. If a unit does, the
hit has the reaction of the rule. A place with no answer, or with a reason
for no answer, is no hit: the reader says with such a reason that the words
correct no denial, as in `not only ... but also`.

`STY-S08`, range without a scale. The text names two things as the ends of a
range: `from startups to banks`. The obligations of the kind `RANGE` are
these places. The answer of the reader gives the scale that joins the two
ends. If the reader finds none, the two things are no ends of a range, and
the place is a hit. A place with a scale, with no answer, or with a reason
for no answer, is no hit.
-/

namespace Baroco.Style

open Baroco.Source
open Baroco.Oblig

/-- The reason of the hit of a denial of a claim that no unit of the text puts forward. -/
def denialOfNobody : String := "nobody puts the denied claim forward"

/-- The reason of the hit of a denial of a claim that a unit of the text puts forward. -/
def denialOfAClaim : String := "a unit of the text puts the denied claim forward"

/-- The obligations of a kind that the reading of a view answers, each with the body of its
answer. A view with no reading has none, and an obligation with a reason for no answer is
not one of them. -/
def answersOf (doc : Doc) (kind : Kind) : List (Obligation × Read.Body) :=
  if doc.reading.isNone then [] else
    ((gen doc).obligations.filter (·.kind == kind)).filterMap fun obligation =>
      (doc.answerTo obligation.key).map (obligation, ·)

/-- The hits of a denial with a correction, in the view of a reader: each obligation of the
kind `NEGC` that the reading answers, at the words from the negation to the correction form.
The hit is a ban if the answer names no unit. -/
def denials (doc : Doc) : List Hit :=
  (answersOf doc .negc).filterMap fun (obligation, body) =>
    match body with
    | .denial none =>
      some { para := obligation.para, span := obligation.span, why := denialOfNobody
             severity := some .ban }
    | .denial (some _) =>
      some { para := obligation.para, span := obligation.span, why := denialOfAClaim }
    | _ => none

/-- The reason of the hit of a range whose two ends no scale joins. -/
def rangeWithNoScale : String := "no scale joins the two ends of the range"

/-- The hits of a range without a scale, in the view of a reader: each obligation of the
kind `RANGE` whose answer names no scale, at the words from the start form to the end
form. -/
def scalelessRanges (doc : Doc) : List Hit :=
  (answersOf doc .range).filterMap fun (obligation, body) =>
    match body with
    | .range none =>
      some { para := obligation.para, span := obligation.span, why := rangeWithNoScale }
    | _ => none

end Baroco.Style
