import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.ScalarLp
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
universe u

namespace Specs.JointAnalysis.AN03.C03_05

def rn_signed : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (ν : SignedMeasure X), ν.variation ≪ μ →
    ∃! h : Lp ℝ 1 μ, ∀ E, MeasurableSet E →
      (ν E = ∫ x in E, h x ∂μ) ∧
      (ν.variation E = ∫⁻ x in E, ENNReal.ofReal ‖h x‖ ∂μ)

def rn_complex : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (ν : ComplexMeasure X), ν.variation ≪ μ →
    ∃! h : Lp ℂ 1 μ, ∀ E, MeasurableSet E →
      (ν E = ∫ x in E, h x ∂μ) ∧
      (ν.variation E = ∫⁻ x in E, ENNReal.ofReal ‖h x‖ ∂μ)

end Specs.JointAnalysis.AN03.C03_05
