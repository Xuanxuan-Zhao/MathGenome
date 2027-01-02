import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Modular

namespace IndexGeometry.AN10.Modular.Spec
open Star.Spec C05.Spec
open scoped ComplexOrder
universe u

/-- The cyclic vector realization of a faithful normal state, identifying
the original algebra normally with its represented image. -/
def normalStateModel : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ φ : M →L[ℂ] ℂ, (∀ a : M, 0 ≤ φ (star a * a)) → ‖φ‖ = 1 →
    isNormalFunctional H M φ.toLinearMap →
    (∀ a : M, φ (star a * a) = 0 → a = 0) →
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (N : StarSubalgebra ℂ (Operator K)) (Ω : K)
      (e : M ≃⋆ₐ[ℂ] N),
      Setting K N Ω ∧ (∀ a, φ a = phi K N Ω (e a)) ∧
      isNormal H K M N e.toAlgEquiv.toLinearEquiv.toLinearMap ∧
      isNormal K H N M e.symm.toAlgEquiv.toLinearEquiv.toLinearMap

end IndexGeometry.AN10.Modular.Spec
