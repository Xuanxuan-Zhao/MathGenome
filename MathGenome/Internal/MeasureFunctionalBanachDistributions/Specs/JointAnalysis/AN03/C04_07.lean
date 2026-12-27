import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory
open scoped ENNReal
universe u v

namespace Specs.JointAnalysis.AN03.C04_07

def joint_density_kernel : Prop :=
  ∀ {S : Type u} {T : Type v} [MeasurableSpace S] [MeasurableSpace T]
    (α : Measure S) (β : Measure T) [SigmaFinite α] [SigmaFinite β]
    (M : Measure (S × T)) [IsProbabilityMeasure M]
    (p : S × T → ℝ≥0∞), Measurable p →
    (∀ E : Set (S × T), MeasurableSet E → M E = ∫⁻ z in E, p z ∂α.prod β) →
    ∀ t₀ : T,
    let r := fun s : S => ∫⁻ t, p (s,t) ∂β
    let μ := M.map Prod.fst
    Measurable r ∧ μ = α.withDensity r ∧ (∫⁻ s, r s ∂α) = 1 ∧
    (∀ᵐ s ∂α, r s < ∞) ∧ (∀ᵐ s ∂μ, 0 < r s ∧ r s < ∞) ∧
    ∃ K : Kernel S T, IsMarkovKernel K ∧
      (∀ s (B : Set T), MeasurableSet B →
        K s B = if 0 < r s ∧ r s < ∞ then
          (r s)⁻¹ * ∫⁻ t in B, p (s,t) ∂β else B.indicator (fun _ => 1) t₀) ∧
      M = μ.compProd K

end Specs.JointAnalysis.AN03.C04_07
