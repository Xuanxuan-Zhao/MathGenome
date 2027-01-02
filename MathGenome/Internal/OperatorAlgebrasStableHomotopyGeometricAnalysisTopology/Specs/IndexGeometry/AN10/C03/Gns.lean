import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.C03.Gns.Spec
open IndexGeometry.AN10.Star.Spec States.Spec
open scoped InnerProductSpace
universe u v w

def Existence : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ), IsPositiveFunctional A f →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : Representation A H) (ξ : H),
      Nondegenerate A H π ∧ Cyclic A H π ξ ∧
      (∀ a, f a = ⟪ξ, π a ξ⟫_ℂ) ∧ ‖ξ‖ ^ 2 = ‖f‖ ∧
      (∀ a b, ⟪π a ξ, π b ξ⟫_ℂ = f (star a * b)) ∧
      (∀ x a, π x (π a ξ) = π (x * a) ξ)

def Uniqueness : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ)
    (H : Type v) (K : Type w)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : Representation A H) (ρ : Representation A K) (ξ : H) (η : K),
    Cyclic A H π ξ → Cyclic A K ρ η →
    (∀ a, f a = ⟪ξ, π a ξ⟫_ℂ) → (∀ a, f a = ⟪η, ρ a η⟫_ℂ) →
    ∃! U : H ≃ₗᵢ[ℂ] K, U ξ = η ∧ ∀ a x, U (π a x) = ρ a (U x)

end IndexGeometry.AN10.C03.Gns.Spec
