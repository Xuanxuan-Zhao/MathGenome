import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Support

namespace IndexGeometry.AN10.C05.Spec
open Star.Spec
open scoped ComplexOrder
universe u v

def countablyDecomposable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (Operator H)) : Prop :=
  ∀ (ι : Type v) (P : ι → M), (∀ i, IsStarProjection (P i)) →
    (∀ i, P i ≠ 0) → Pairwise (fun i j => P i * P j = 0) → Countable ι

/-- AN-10 5.8. Include families in the algebra's universe and in any given universe. -/
def normalSupport : Prop :=
  Support.Spec.support.{u} ∧
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M → Nontrivial M →
    ((∃ φ : M →L[ℂ] ℂ, (∀ x : M, 0 ≤ φ (star x * x)) ∧ ‖φ‖ = 1 ∧
      isNormalFunctional H M φ.toLinearMap ∧ (∀ x : M, φ (star x * x) = 0 → x = 0)) ↔
      countablyDecomposable.{u,u} M ∧ countablyDecomposable.{u,v} M)

end IndexGeometry.AN10.C05.Spec
