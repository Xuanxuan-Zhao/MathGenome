import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open Set Metric MeasureTheory

namespace Specs.JointAnalysis.AN03

universe u

/-- Count every occurrence, including repetitions across subfamilies, at each point. -/
def boundedOverlap : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ N : ℕ, ∀ (ι : Type u)
    (c : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ),
    (∀ j, 0 < r j) → (∃ R : ℝ, ∀ j, r j ≤ R) →
    ∃ s : Fin N → Set ι,
      (∀ i, (s i).PairwiseDisjoint fun j => closedBall (c j) (r j)) ∧
      range c ⊆ ⋃ i, ⋃ j ∈ s i, ball (c j) (r j) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        Nonempty ({p : Fin N × ι // p.2 ∈ s p.1 ∧ x ∈ closedBall (c p.2) (r p.2)} ↪ Fin N)

def disjointCoverAE : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν]
    (E : Set (EuclideanSpace ℝ (Fin d))) (A : EuclideanSpace ℝ (Fin d) → Set ℝ),
    (∀ x ∈ E, ∀ δ > 0, (A x ∩ Ioo 0 δ).Nonempty) →
    ∃ (t : Set (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d) → ℝ),
      t.Countable ∧ t ⊆ E ∧ (∀ x ∈ t, r x ∈ A x ∩ Ioo 0 1) ∧
      ν (E \ ⋃ x ∈ t, closedBall x (r x)) = 0 ∧
      t.PairwiseDisjoint fun x => closedBall x (r x)

end Specs.JointAnalysis.AN03
