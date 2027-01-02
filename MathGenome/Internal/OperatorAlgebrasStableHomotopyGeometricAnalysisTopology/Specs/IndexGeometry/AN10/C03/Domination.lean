import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States

namespace IndexGeometry.AN10.C03.Domination.Spec
open scoped InnerProductSpace
open States.Spec
universe u v

def Correspondence : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (H : Type v) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (φ : A →L[ℂ] ℂ), Star.Spec.Cyclic A H π ξ →
    (∀ a, φ a = ⟪ξ, π a ξ⟫_ℂ) →
    ∃ E : {D : H →L[ℂ] H // 0 ≤ D ∧ D ≤ 1 ∧ D ∈ Star.Spec.commutant H (Set.range π)} ≃
      {ψ : A →L[ℂ] ℂ // IsPositiveFunctional A ψ ∧ IsPositiveFunctional A (φ - ψ)},
      ∀ D a, (E D).val a = ⟪ξ, D.val (π a ξ)⟫_ℂ ∧
        (E D).val a = ⟪CFC.sqrt D.val ξ, π a (CFC.sqrt D.val ξ)⟫_ℂ

end IndexGeometry.AN10.C03.Domination.Spec
