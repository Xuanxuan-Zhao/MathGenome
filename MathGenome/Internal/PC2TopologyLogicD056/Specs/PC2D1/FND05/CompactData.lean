import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames

namespace PC2D1.FND05.CompactData
open MetricNames
universe u
variable {X : Type u} [MetricSpace X]

/-- Entries are indices in the given dense sequence. -/
def IsNet (a : ℕ → X) (n : ℕ) (l : List ℕ) : Prop :=
  ∀ x : X, ∃ i ∈ l, x ∈ Metric.ball (a i) (MetricNames.error n)

def HasNets (a : ℕ → X) : Prop :=
  ∃ f : ℕ → List ℕ, Computable f ∧ ∀ n, IsNet a n (f n)

/-- Package the hypotheses with the net condition for use outside D02-04. -/
def ComputablyCompact (a : ℕ → X) : Prop :=
  Presentation a ∧ CompleteSpace X ∧ HasNets a

/-- Each list entry codes one basic ball, with no pause convention inside the list. -/
def BasicCover (a : ℕ → X) (l : List ℕ) : Prop :=
  ∀ x : X, ∃ k ∈ l, x ∈ basic a k

/-- A pause is none. Every list coding a cover must occur, in any order
and with any repetitions of balls. -/
def EnumerableCovers (a : ℕ → X) : Prop :=
  ∃ f : ℕ → Option (List ℕ), Computable f ∧
    ∀ l, BasicCover a l ↔ ∃ t, f t = some l

def CompactAndEnumerable (a : ℕ → X) : Prop :=
  IsCompact (Set.univ : Set X) ∧ EnumerableCovers a

/-- One program halts on input zero exactly for names covering the space.
The only oracle information is the input stream, as in MetricNames.Realizes. -/
def SemidecidableCoverage (a : ℕ → X) : Prop :=
  ∃ e : ℕ, ∀ (p : Name) (U : Set X), OpenName a p U →
    ((Oracle.phi e (Oracle.join ∅ (graph p)) 0).Dom ↔ U = Set.univ)

namespace Types
def net := {X : Type u} → [MetricSpace X] → (ℕ → X) → ℕ → List ℕ → Prop
def property := {X : Type u} → [MetricSpace X] → (ℕ → X) → Prop
def cover := {X : Type u} → [MetricSpace X] → (ℕ → X) → List ℕ → Prop
end Types
end PC2D1.FND05.CompactData
