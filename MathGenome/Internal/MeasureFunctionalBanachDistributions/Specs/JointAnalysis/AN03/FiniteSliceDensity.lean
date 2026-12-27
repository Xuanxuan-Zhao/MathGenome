import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.LocalRepresentation

open MeasureTheory
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.FiniteSliceDensity

def boundedIntegral : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (C : ℝ), 0 ≤ C →
    ν ≤ ENNReal.ofReal C • μ →
    ∃ L : Lp ℝ 1 μ →L[ℝ] ℝ, ‖L‖ ≤ C ∧ ∀ f : Lp ℝ 1 μ,
      Integrable f ν ∧ (∫ x, |f x| ∂ν) ≤ C * ‖f‖ ∧ L f = ∫ x, f x ∂ν

def finiteSliceDensity : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (C : ℝ),
    D02_01.localizableValue μ → 0 ≤ C → ν ≤ ENNReal.ofReal C • μ →
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ C) ∧
      (∀ E : Set X, MeasurableSet E → μ E < ∞ →
        ν E = ∫⁻ x in E, ENNReal.ofReal (g x) ∂μ) ∧
      ∀ h : X → ℝ, Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ C) →
        (∀ E : Set X, MeasurableSet E → μ E < ∞ →
          ν E = ∫⁻ x in E, ENNReal.ofReal (h x) ∂μ) → h =ᵐ[μ] g

end Specs.JointAnalysis.AN03.FiniteSliceDensity
