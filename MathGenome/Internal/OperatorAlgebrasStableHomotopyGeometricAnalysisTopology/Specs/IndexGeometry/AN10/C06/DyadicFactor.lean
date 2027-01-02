import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DyadicClosure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.Dimension

namespace IndexGeometry.AN10.C06.Spec
open Star.Spec Projections.Spec IndexGeometry.AN10.Dyadic
open scoped Matrix.Norms.L2Operator InnerProductSpace

def dyadicFactor : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (i : ∀ n, Mat n →⋆ₐ[ℂ] A)
    (τ : A →L[ℂ] ℂ), Completion A i τ →
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (π : A →⋆ₐ[ℂ] Operator H) (Ω : H)
    (R : StarSubalgebra ℂ (Operator H)) (t : R →L[ℂ] ℂ),
    DenseRange (fun a => π a Ω) ∧ ‖Ω‖ = 1 ∧ (∀ a, τ a = ⟪Ω, π a Ω⟫_ℂ) ∧
    (R : Set (Operator H)) = Set.centralizer (Set.centralizer (Set.range π)) ∧
    (R : Set (Operator H)) = @closure _ (C05.Spec.sot H) (⋃ n, Set.range (π.comp (i n))) ∧
    (∀ n, Function.Injective (π.comp (i n))) ∧
    (¬ FiniteDimensional ℂ R) ∧ isTypeII₁Factor H R ∧
    (∀ x : R, t x = ⟪Ω, x.val Ω⟫_ℂ) ∧ tracial t ∧
    (∀ x : R, t (star x * x) = 0 → x = 0) ∧ C05.Spec.isNormalFunctional H R t.toLinearMap ∧
    ∀ σ : R →L[ℂ] ℂ, tracial σ → σ = t

end IndexGeometry.AN10.C06.Spec
