import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.FiniteSliceDensity

open MeasureTheory
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.D02_07

def sliceCondition {X : Type u} [MeasurableSpace X] (μ ν : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    ν A = ⨆ (E : Set X) (_ : E ⊆ A) (_ : MeasurableSet E) (_ : μ E < ∞), ν E

def boundedDensities : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) (C : ℝ),
    D02_01.localizableValue μ → 0 ≤ C → ν ≤ ENNReal.ofReal C • μ →
    ∃ g : X → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ C) ∧
      (∀ E : Set X, MeasurableSet E → μ E < ∞ →
        ν E = ∫⁻ x in E, ENNReal.ofReal (g x) ∂μ) ∧
      (∀ h : X → ℝ, Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ C) →
        (∀ E : Set X, MeasurableSet E → μ E < ∞ →
          ν E = ∫⁻ x in E, ENNReal.ofReal (h x) ∂μ) → h =ᵐ[μ] g) ∧
      ((∀ A : Set X, MeasurableSet A →
        ν A = ∫⁻ x in A, ENNReal.ofReal (g x) ∂μ) ↔ sliceCondition μ ν) ∧
      (∀ S : Set X, MeasurableSet S → ν Sᶜ = 0 → SigmaFinite (μ.restrict S) →
        sliceCondition μ ν)

end Specs.JointAnalysis.AN03.D02_07
