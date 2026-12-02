import Baroco.Style.Lexical
import Baroco.Style.Sentences

/-!
# Detectors for estimative language

An estimate of likelihood uses the terms of one scale. The scale has two
columns of terms with the same sense, such as `likely` and `probable`. The
lexicon holds the columns in the classes `estimative-first` and
`estimative-second`, the levels of confidence in the class `confidence`, and
the words of certainty in the class `certainty`.
-/

namespace Baroco.Style

open Baroco.Source

/-- The classes of the lexicon with the two columns of the estimative scale. -/
def scaleColumns : List String := ["estimative-first", "estimative-second"]

/-- Are the words of `inner` words of `outer`, in one paragraph? -/
private def isInside (inner outer : Hit) : Bool :=
  inner.para == outer.para && outer.span.start ≤ inner.span.start &&
  inner.span.stop ≤ outer.span.stop

/-- The hits without each hit whose words are words of a longer hit of the list. -/
private def outermost (hits : List Hit) : List Hit :=
  hits.filter fun hit =>
    !hits.any fun other => isInside hit other && hit.span != other.span

/-- The terms of the estimative scale in a document, each with its column as the reason. A
term inside a longer term, such as `likely` in `very likely`, is not a term of its own. -/
def scaleTerms (doc : Doc) : List Hit :=
  outermost (scaleColumns.flatMap fun column => lexical column doc)

/-- The hits of mixed scale terms: when a document has terms of both columns, each term of
the column that is not the column of the first term of the document. -/
def mixedScale (doc : Doc) : List Hit :=
  let terms := inTextOrder doc (scaleTerms doc)
  match terms.head? with
  | none => []
  | some first =>
    (terms.filter (·.why != first.why)).map fun term =>
      { term with why := s!"{term.why} in a document that starts with {first.why}" }

/-- The hits of likelihood and confidence together: a sentence with a term of the estimative
scale and a level of confidence. The hit is the words from the first of them to the last. -/
def withConfidence (doc : Doc) : List Hit :=
  let terms := scaleTerms doc
  let levels := lexical "confidence" doc
  doc.paras.flatMap fun para =>
    para.sentences.filterMap fun sentence =>
      let here (hits : List Hit) : List Span :=
        (hits.filter fun hit =>
          hit.para == para.block.id && sentence.start ≤ hit.span.start &&
          hit.span.stop ≤ sentence.stop).map (·.span)
      match here terms, here levels with
      | term :: moreTerms, level :: moreLevels =>
        let spans := term :: level :: (moreTerms ++ moreLevels)
        some { para := para.block.id
               span := ⟨spans.foldl (fun least span => min least span.start) term.start,
                        spans.foldl (fun most span => max most span.stop) term.stop⟩
               why := "a term of the estimative scale and a level of confidence in one sentence" }
      | _, _ => none

/-- The hits of words of certainty: each member of the class `certainty` that is not a part
of a term of the estimative scale, as `certain` is in `almost certain`. -/
def certaintyWords (doc : Doc) : List Hit :=
  let terms := scaleTerms doc
  (lexical "certainty" doc).filter fun hit => !terms.any (isInside hit)

end Baroco.Style
