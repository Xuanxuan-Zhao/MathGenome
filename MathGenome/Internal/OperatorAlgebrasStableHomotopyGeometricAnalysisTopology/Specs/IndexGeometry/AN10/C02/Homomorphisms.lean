import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Quotient
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C02.Calculus

namespace IndexGeometry.AN10.C02.Homomorphisms.Spec
open IndexGeometry.AN10.Star.Spec (inclusion)
open ExpandedFA.CStar.AutomaticHomomorphismControl
universe u v

def QuotientAndControl : Prop :=
  IndexGeometry.AN10.Quotient.Spec.Properties.{u} ∧
  Spec.Contractive.{u,v} ∧ Spec.InjectiveIsometry.{u,v} ∧ Spec.ClosedRange.{u,v}

/-- The two calculus maps are characterized as in AN-10 Theorem 2.4. -/
def UnitalNaturality : Prop :=
  ∀ (A : Type u) (B : Type v) [CStarAlgebra A] [CStarAlgebra B]
    (φ : A →⋆ₐ[ℂ] B) (a : A), IsStarNormal a →
    IsStarNormal (φ a) ∧
    ∃ h : spectrum ℂ (φ a) ⊆ spectrum ℂ a,
    ∀ (Φ : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A)
      (Ψ : C(spectrum ℂ (φ a), ℂ) →⋆ₐ[ℂ] B),
      Continuous Φ → Continuous Ψ →
      Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ a)) = a →
      Ψ ((ContinuousMap.id ℂ).restrict (spectrum ℂ (φ a))) = φ a →
      ∀ f, φ (Φ f) = Ψ (f.comp ⟨Set.inclusion h, continuous_inclusion h⟩)

/-- The witness b is the source calculus value in the original algebra.
Its image gives the restricted calculus value in the target algebra. -/
def AugmentedNaturality : Prop :=
  ∀ (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (a : A), IsStarNormal a →
    IsStarNormal (φ a) ∧
    ∃ (h : spectrum ℂ (inclusion B (φ a)) ⊆ spectrum ℂ (inclusion A a))
      (h₀ : (0 : ℂ) ∈ spectrum ℂ (inclusion A a)),
    ∀ (Φ : C(spectrum ℂ (inclusion A a), ℂ) →⋆ₐ[ℂ] Unitization ℂ A)
      (Ψ : C(spectrum ℂ (inclusion B (φ a)), ℂ) →⋆ₐ[ℂ] Unitization ℂ B),
      Continuous Φ → Continuous Ψ →
      Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ (inclusion A a))) = inclusion A a →
      Ψ ((ContinuousMap.id ℂ).restrict (spectrum ℂ (inclusion B (φ a)))) = inclusion B (φ a) →
      ∀ f : C(spectrum ℂ (inclusion A a), ℂ), f ⟨0, h₀⟩ = 0 →
        ∃ b : A, inclusion A b = Φ f ∧
          inclusion B (φ b) = Ψ (f.comp ⟨Set.inclusion h, continuous_inclusion h⟩)

end IndexGeometry.AN10.C02.Homomorphisms.Spec
