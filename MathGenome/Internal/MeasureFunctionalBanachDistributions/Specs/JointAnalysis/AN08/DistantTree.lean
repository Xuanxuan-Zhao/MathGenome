import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set MeasureTheory
namespace Specs.JointAnalysis.AN08

universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An interval step function. Only its restriction to D is used. -/
structure IntervalLevel (D : Set ℝ) (S : Set X) where
  cells : Set (Set ℝ)
  finite : cells.Finite
  cover : ⋃₀ cells = D
  disjoint : cells.PairwiseDisjoint id
  interval : ∀ A ∈ cells, ∃ a b : ℝ, a < b ∧ A = Ico a b
  val : ℝ → X
  range_mem : ∀ t ∈ D, val t ∈ S
  constant : ∀ A ∈ cells, ∀ s ∈ A, ∀ t ∈ A, val s = val t

open scoped Classical in
def DistantStep {D : Set ℝ} {S : Set X} (ε η : ℝ)
    (p q : IntervalLevel D S) : Prop :=
  (∀ B ∈ q.cells, ∃ A ∈ p.cells, B ⊆ A) ∧
  (∀ t ∈ D, ε ≤ dist (q.val t) (p.val t)) ∧
  ∀ A ∈ p.cells, ∀ t ∈ A,
    dist ((volume.real A)⁻¹ • ∫ s in A, q.val s) (p.val t) < η

def distantTreeType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : Set X}, S.Nonempty → Bornology.IsBounded S →
    ∀ {ε : ℝ}, 0 < ε →
    (∀ x ∈ S, x ∈ closedConvexHull ℝ (S \ Metric.ball x ε)) →
    ∀ η : ℕ → ℝ, (∀ n, 0 < η n) →
    ∃ p : ℕ → IntervalLevel (Ico 0 1) S,
      (p 0).cells = {Ico 0 1} ∧ ∀ n, DistantStep ε (η n) (p n) (p (n+1))

end Specs.JointAnalysis.AN08
