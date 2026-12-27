import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Specs.JointAnalysis.AN03.C05_06

/-- Borel witnesses on the real line. The centered mean oscillation uses
the open interval ball, with radii tending to zero from above. -/
def shrinking_sets : Prop :=
  ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧ LocallyIntegrable f volume ∧
    ∃ S : Set ℝ, MeasurableSet S ∧ 0 < volume S ∧ ∀ x ∈ S,
      Tendsto (fun r : ℝ => ⨍ y in Ioo (x-r) (x+r), ‖f y - f x‖ ∂volume)
        (𝓝[>] 0) (𝓝 0) ∧ f x = 1 ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ E : Set ℝ, MeasurableSet E ∧
        0 < volume E ∧ volume E < ∞ ∧ x ∈ E ∧ E ⊆ Ioo (x-r) (x+r) ∧
        (⨍ y in E, f y ∂volume) = 0

end Specs.JointAnalysis.AN03.C05_06
