import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Egorov

open MeasureTheory Filter
open scoped Topology
universe u

namespace Specs.JointAnalysis.AN03.C02_07

def egorovReal : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℝ) (g : X → ℝ),
    (∀ n, Measurable (f n)) → Measurable g →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ ε : ℝ, 0 < ε → ∃ N : Set X, MeasurableSet N ∧ μ N < ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop Nᶜ

def egorovComplex : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → X → ℂ) (g : X → ℂ),
    (∀ n, Measurable (f n)) → Measurable g →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ ε : ℝ, 0 < ε → ∃ N : Set X, MeasurableSet N ∧ μ N < ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop Nᶜ

end Specs.JointAnalysis.AN03.C02_07
