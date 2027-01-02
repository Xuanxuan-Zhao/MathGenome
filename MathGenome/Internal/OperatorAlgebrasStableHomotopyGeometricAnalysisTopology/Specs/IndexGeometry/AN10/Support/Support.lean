import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Normality

namespace IndexGeometry.AN10.Support.Spec
open IndexGeometry.AN10.Star.Spec IndexGeometry.AN10.C05.Spec
open scoped ComplexOrder
universe u

/-- Joins in the projection order of M, including the empty join. -/
def nullJoins : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ φ (star x * x)) →
    isNormalFunctional H M φ.toLinearMap →
    ∀ S : Set M, (∀ p ∈ S, IsStarProjection p ∧ φ p = 0) →
    ∃ r : M, IsStarProjection r ∧ φ r = 0 ∧ (∀ p ∈ S, p.val ≤ r.val) ∧
      ∀ q : M, IsStarProjection q → (∀ p ∈ S, p.val ≤ q.val) → r.val ≤ q.val

/-- AN-10 L1162–1168. The corner consists of elements fixed by compression. -/
def support : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ φ (star x * x)) →
    isNormalFunctional H M φ.toLinearMap →
    ∃ s : M, IsStarProjection s ∧ φ (1 - s) = 0 ∧
      (∀ q : M, IsStarProjection q → φ (1 - q) = 0 → s.val ≤ q.val) ∧
      (∀ x : M, φ x = φ (s * x * s)) ∧
      ∀ a : M, 0 ≤ a.val → s * a * s = a → φ a = 0 → a = 0

end IndexGeometry.AN10.Support.Spec
