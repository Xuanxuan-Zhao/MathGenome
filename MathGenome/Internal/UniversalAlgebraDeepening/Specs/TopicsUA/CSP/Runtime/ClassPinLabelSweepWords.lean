import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

namespace TopicsUA.CSP.ClassPinLabelSweepWordsSpec

open TimeModelSpec (Word unary separatePair polyTime)
open FrameEncodingSpec (TableRecord writeList writeTable)
open FrameWordScansSpec (writeCounted)

/-- Source ordinal, destination ordinal, old source label, and the complete
occurrence, in that order. -/
abbrev EdgeArgument := Word × Word × Word × Word

def edgeInput (p : EdgeArgument) : Word :=
  separatePair (p.1, separatePair (p.2.1, separatePair p.2.2))

/-- The ordered ordinal list, all occurrences, and the previous label vector. -/
abbrev Context := Word × Word × Word

def contextInput (p : Context) : Word :=
  separatePair (p.1, separatePair p.2)

def iterationInput (p : Nat × Context) : Word :=
  unary p.1 ++ contextInput p.2

def canonicalContext {Label : Type} (encode : Option Label → Word)
    (n : Nat) (tables : List TableRecord) (old : List (Option Label)) : Context :=
  (writeList unary (List.range n), writeList writeTable tables, writeCounted (old.map encode))

/-- Absent labels use a single false bit. Present labels start with true
and their complete words are bounded by the fixed width. -/
def LabelEncoding {Label : Type} (width : Nat) (encode : Option Label → Word) : Prop :=
  1 ≤ width ∧ encode none = [false] ∧
    ∀ label : Label, (encode (some label)).headD false = true ∧
      (encode (some label)).length ≤ width

abbrev Transport (Label : Type) :=
  Nat → Nat → Option Label → TableRecord → Option Label

/-- Each destination retains its old label if available. Otherwise sources
are tried in ascending ordinal order and occurrences in stored order.
All lookups in a round refer to the same old vector. -/
def round {Label : Type} (transport : Transport Label)
    (n : Nat) (tables : List TableRecord) (old : List (Option Label)) : List (Option Label) :=
  (List.range n).map fun dst =>
    (old[dst]?).join.orElse fun _ =>
      (List.range n).findSome? fun src =>
        tables.findSome? (transport src dst (old[src]?).join)

def stages {Label : Type} (transport : Transport Label)
    (n : Nat) (tables : List TableRecord) (old : List (Option Label)) :
    Nat → List (Option Label)
  | 0 => old
  | fuel + 1 => round transport n tables (stages transport n tables old fuel)

structure Operations where
  sweep : Context → Word
  iterate : Nat × Context → Word

/-- Only transport on the supplied canonical occurrences needs a semantic
specification. The machine bounds hold on all typed word fields. -/
def Compiler : Prop :=
  ∀ (width : Nat) (edge : EdgeArgument → Word), polyTime edgeInput id edge →
    ∃ ops : Operations,
      polyTime contextInput id ops.sweep ∧
      polyTime iterationInput id ops.iterate ∧
      (∀ p, (ops.sweep p).length ≤ (2 * width + 2) * p.1.length + 1) ∧
      ∀ {Label : Type} (encode : Option Label → Word) (transport : Transport Label),
        LabelEncoding width encode →
        ∀ (n : Nat) (tables : List TableRecord),
          (∀ src < n, ∀ dst < n, ∀ T ∈ tables, ∀ l : Option Label,
            edge (unary src, unary dst, encode l, writeTable T) = encode (transport src dst l T)) →
          ∀ old : List (Option Label),
          ops.sweep (canonicalContext encode n tables old) =
              writeCounted ((round transport n tables old).map encode) ∧
            ∀ fuel : Nat,
              ops.iterate (fuel, canonicalContext encode n tables old) =
                writeCounted ((stages transport n tables old fuel).map encode)

end TopicsUA.CSP.ClassPinLabelSweepWordsSpec
