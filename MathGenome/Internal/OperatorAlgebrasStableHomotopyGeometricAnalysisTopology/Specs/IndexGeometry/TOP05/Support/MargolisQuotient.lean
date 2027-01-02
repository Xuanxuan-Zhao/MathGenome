import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisCore

namespace IndexGeometry.TOP05.MargolisQuotientSpec
open MargolisLineSpec MargolisLine

def predicate := ∀ {p : ℕ}, Steenrod p → Set (Op p) → Op p → ℕ → Prop

/-- In a factor-closed stage an index occurs iff its singleton occurs.
The count bound excludes exactly the next power and all higher powers. -/
def choice {p : ℕ} (_A : Steenrod p) (C : Set (Op p)) (x : Op p) (r : ℕ) : Prop :=
  x ∈ C ∧
  ((∃ j, p ≠ 2 ∧ x.2.val = ([],[j]) ∧ r = 2 ∧
    ∀ i ∈ C, (∀ t ∈ i.2.val.1, j < t) ∧ (∀ k ∈ i.2.val.2, j ≤ k)) ∨
   (∃ t s : ℕ, 0 < t ∧ x.2.val = (List.replicate (p^s) t,[]) ∧ r = p ∧
    ∀ i ∈ C, (∀ u ∈ i.2.val.1, t ≤ u) ∧ (∀ k ∈ i.2.val.2, t ≤ k) ∧
      i.2.val.1.count t < p^(s+1)))

def existence : Prop :=
  ∀ {p : ℕ}, p.Prime → ∀ {A : Steenrod p} {C : Set (Op p)}, FiniteHopf A C →
    (∃ i ∈ C, 0 < i.1) → ∃ x r, choice A C x r

def quotient : Prop :=
  ∀ {p : ℕ}, p.Prime → ∀ {A : Steenrod p} {C : Set (Op p)} {x : Op p} {r : ℕ},
    FiniteHopf A C → choice A C x r → 0 < x.1 ∧ Exterior.rest C x ⊂ C ∧
      FiniteHopf A (Exterior.rest C x) ∧ Periodic.Cyclic A (Exterior.rest C x) C x (r-1)

end IndexGeometry.TOP05.MargolisQuotientSpec
