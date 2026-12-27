import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_04
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

open MeasureTheory
open scoped ENNReal
universe u

namespace Specs.JointAnalysis.AN03.C03_04
open C02_04

def positiveRadonNikodym : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
    [SigmaFinite μ] [SigmaFinite ν], ν ≪ μ →
    ∃ h : X → ℝ≥0∞, Measurable h ∧ (∀ᵐ x ∂μ, h x < ∞) ∧
      (∀ E, MeasurableSet E → ν E = nonnegativeIntegral_value (μ.restrict E) h) ∧
      (∀ k : X → ℝ≥0∞, Measurable k →
        (∀ E, MeasurableSet E → ν E = nonnegativeIntegral_value (μ.restrict E) k) →
        h =ᵐ[μ] k) ∧
      (IsFiniteMeasure ν → nonnegativeIntegral_value μ h < ∞ ∧
        scalarIntegrable_value μ (fun x => (h x).toReal) ∧
        (∀ x, ENNReal.ofReal (h x).toReal = h x))

end Specs.JointAnalysis.AN03.C03_04
