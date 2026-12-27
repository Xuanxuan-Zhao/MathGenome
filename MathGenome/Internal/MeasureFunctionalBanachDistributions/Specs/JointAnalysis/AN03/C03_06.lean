import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_04
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch15.LebesgueDecompositionFiniteTarget

open MeasureTheory
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.C03_06

open Specs.D11.Ch15.LebesgueDecompositionFiniteTarget

def signed : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (ν : SignedMeasure X),
    ∃ a s : SignedMeasure X, Decomposition ν μ a s ∧
      ((∀ E, MeasurableSet E → 0 ≤ ν E) →
        ∀ E, MeasurableSet E → 0 ≤ a E ∧ 0 ≤ s E) ∧
      (SigmaFinite μ → ∃ h : Lp ℝ 1 μ, ∀ E, MeasurableSet E → a E = ∫ x in E, h x ∂μ)

def complex : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) (ν : ComplexMeasure X),
    ∃ a s : ComplexMeasure X, Decomposition ν μ a s ∧
      ((∀ E, MeasurableSet E → ∃ r : ℝ, 0 ≤ r ∧ ν E = (r : ℂ)) →
        ∀ E, MeasurableSet E →
          (∃ r : ℝ, 0 ≤ r ∧ a E = (r : ℂ)) ∧ (∃ r : ℝ, 0 ≤ r ∧ s E = (r : ℂ))) ∧
      (SigmaFinite μ → ∃ h : Lp ℂ 1 μ, ∀ E, MeasurableSet E → a E = ∫ x in E, h x ∂μ)

def positiveParts {X : Type u} [MeasurableSpace X] (μ ν a s : Measure X) : Prop :=
  ν = a + s ∧ a ≪ μ ∧ (∃ N, MeasurableSet N ∧ s Nᶜ = 0 ∧ μ N = 0) ∧
  ∀ a' s' : Measure X, ν = a' + s' → a' ≪ μ →
    (∃ N, MeasurableSet N ∧ s' Nᶜ = 0 ∧ μ N = 0) → a' = a ∧ s' = s

def finitePositive : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure ν],
    ∃ a s : Measure X, IsFiniteMeasure a ∧ IsFiniteMeasure s ∧ positiveParts μ ν a s ∧
      (SigmaFinite μ → ∃ h : Lp ℝ 1 μ, (∀ᵐ x ∂μ, 0 ≤ h x) ∧
        ∀ E, MeasurableSet E → a E = ∫⁻ x in E, ENNReal.ofReal (h x) ∂μ)

def sigmaFinitePositive : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν],
    ∃ a s : Measure X, SigmaFinite a ∧ SigmaFinite s ∧ positiveParts μ ν a s ∧
      ∃ h : X → ℝ≥0∞, Measurable h ∧ (∀ x, h x < ∞) ∧
        ∀ E, MeasurableSet E → a E = ∫⁻ x in E, h x ∂μ

end Specs.JointAnalysis.AN03.C03_06
