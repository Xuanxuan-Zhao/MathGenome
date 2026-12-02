import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

namespace TopicsUA.CSP.ClassPinRepinTableWordsSpec

open FrameEncodingSpec (TableRecord writeList writeTable)
open FrameWordScansSpec (writeCounted)
open TimeModelSpec (Word pairWords polyTime separatePair unary)

/-- The retained ambient ordinals, the exact local caps and the projected
occurrences are three independently delimited fields. -/
def arguments (p : Word × Word × Word) : Word :=
  pairWords (pairWords p.1 p.2.1) p.2.2

/-- Remap the local scope into ambient ordinals for the structural key. -/
def keyTable (retained : List Nat) (T : TableRecord) : TableRecord :=
  ⟨T.scope.map (fun i => retained[i]?.getD 0), T.rows⟩

/-- A row must give exactly one value in the cap of each scope position. -/
def rowFits (localCaps : List (List Nat)) (row : List Nat) : Bool :=
  (row.length == localCaps.length) &&
    (row.zip localCaps).all (fun (a, cap) => cap.contains a)

/-- Restrict only the row list, in the original local scope. -/
def rawTable (caps : List (List Nat)) (T : TableRecord) : TableRecord :=
  let localCaps := T.scope.map (fun i => caps[i]?.getD [])
  ⟨T.scope, T.rows.filter (rowFits localCaps)⟩

/-- The cap and row budgets apply to one encoded field at a time. The
two output lists keep all occurrences in order, including repeats and
nullary tables. Time is measured on all input words of the three fields. -/
def RepinTableWords : Prop :=
  ∀ k budget : Nat, ∃ render : Word → Word,
    polyTime id id render ∧
    ∀ (retained : List Nat) (caps : List (List Nat)) (tables : List TableRecord),
      retained.length = caps.length →
      (∀ cap ∈ caps, (writeList unary cap).length ≤ budget) →
      (∀ T ∈ tables, T.scope.Pairwise (· < ·) ∧ T.scope.length ≤ k ∧
        (∀ i ∈ T.scope, i < retained.length ∧ i < caps.length) ∧
        (writeList (writeList unary) T.rows).length ≤ budget) →
      render (arguments (writeCounted (retained.map unary),
        writeCounted (caps.map (writeList unary)), writeList writeTable tables)) =
        separatePair (writeList writeTable (tables.map (keyTable retained)),
          writeList writeTable (tables.map (rawTable caps)))

end TopicsUA.CSP.ClassPinRepinTableWordsSpec
