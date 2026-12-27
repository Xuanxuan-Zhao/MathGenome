import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
universe u
namespace Specs.JointAnalysis.AN03.C03_08

def polar_complex : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (ν : ComplexMeasure X),
    ∃ v : X → ℂ, Measurable v ∧ Integrable v ν.variation ∧
      (∀ᵐ x ∂ν.variation, ‖v x‖ = 1) ∧ (∀ x, ‖v x‖ = 1) ∧
      (∀ E, MeasurableSet E → ν E = ∫ x in E, v x ∂ν.variation) ∧
      ∀ w : X → ℂ, Integrable w ν.variation →
        (∀ E, MeasurableSet E → ν E = ∫ x in E, w x ∂ν.variation) →
        v =ᵐ[ν.variation] w

def polar_signed : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (ν : SignedMeasure X),
    ∃ v : X → ℝ, Measurable v ∧ Integrable v ν.variation ∧
      (∀ x, v x = -1 ∨ v x = 1) ∧
      (∀ E, MeasurableSet E → ν E = ∫ x in E, v x ∂ν.variation) ∧
      ∀ w : X → ℝ, Integrable w ν.variation →
        (∀ E, MeasurableSet E → ν E = ∫ x in E, w x ∂ν.variation) →
        v =ᵐ[ν.variation] w

end Specs.JointAnalysis.AN03.C03_08
