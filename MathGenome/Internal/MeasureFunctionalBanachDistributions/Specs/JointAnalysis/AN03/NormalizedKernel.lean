import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u v

namespace Specs.JointAnalysis.AN03.NormalizedKernel

def exists_kernel : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T]
    (α : Measure S) (β : Measure T) [SigmaFinite α] [SigmaFinite β]
    (t₀ : T) (p : S × T → ℝ≥0∞), Measurable p →
    let r := fun s : S => ∫⁻ t, p (s,t) ∂β
    Measurable r ∧ ∃ K : Kernel S T, IsMarkovKernel K ∧
      (∀ s, K s = if 0 < r s ∧ r s < ∞ then
        (r s)⁻¹ • β.withDensity (fun t => p (s,t)) else Measure.dirac t₀) ∧
      ∀ s (B : Set T), MeasurableSet B →
        K s B = if 0 < r s ∧ r s < ∞ then
          (r s)⁻¹ * ∫⁻ t in B, p (s,t) ∂β else B.indicator (fun _ => 1) t₀

end Specs.JointAnalysis.AN03.NormalizedKernel
