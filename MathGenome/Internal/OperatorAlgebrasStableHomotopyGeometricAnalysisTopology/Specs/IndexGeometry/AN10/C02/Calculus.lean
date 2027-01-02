import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range

namespace IndexGeometry.AN10.C02.Calculus.Spec
open IndexGeometry.AN10.Star.Spec
open ExpandedFA.CStar.ContinuousNormalCalculus
universe u

/-- AN-10, Theorem 2.4. The unital calculus is written with ambient codomain
and exact range. For the forced unitization we identify the image of the
zero-vanishing functions inside that same ambient codomain. -/
def NormalCalculus : Prop :=
  ExpandedFA.CStar.ContinuousNormalCalculus.Spec.NormalCalculus.{u} ∧
  ExpandedFA.CStar.ContinuousNormalCalculus.Spec.NormalCalculusUnique.{u} ∧
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A), IsStarNormal a →
    ∀ Φ : C(spectrum ℂ (inclusion A a), ℂ) →⋆ₐ[ℂ] Unitization ℂ A,
      Continuous Φ →
      Φ ((ContinuousMap.id ℂ).restrict (spectrum ℂ (inclusion A a))) = inclusion A a →
      ∃ h₀ : (0 : ℂ) ∈ spectrum ℂ (inclusion A a),
        (∀ f : C(spectrum ℂ (inclusion A a), ℂ),
          Φ f ∈ Set.range (inclusion A) ↔ f ⟨0, h₀⟩ = 0) ∧
        Φ '' {f | f ⟨0, h₀⟩ = 0} =
          inclusion A '' (NonUnitalStarAlgebra.elemental ℂ a : Set A)

end IndexGeometry.AN10.C02.Calculus.Spec
