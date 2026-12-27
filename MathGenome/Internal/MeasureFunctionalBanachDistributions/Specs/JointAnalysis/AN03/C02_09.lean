import MathGenome.Internal.RealAnalysis.Specs.D11.Ch07.LusinRealLine
import Mathlib.MeasureTheory.Function.Egorov

open MeasureTheory Filter Set Specs.D11.Ch07.LusinRealLine
open scoped Topology ENNReal

namespace Specs.JointAnalysis.AN03.C02_09

/-- Both sequence indices start at zero, corresponding to j-1 and n-1 in the text.
The preimage of K under the inclusion is K viewed inside the domain E. -/
def simultaneous (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (E : Set ℝ), MeasurableSet[realLebesgueSpace] E → volume E < ∞ →
    letI : MeasurableSpace E := realLebesgueSpace.comap Subtype.val
    let μ := @Measure.comap E ℝ _ realLebesgueSpace Subtype.val (volume : Measure ℝ).completion
    ∀ (u : ℕ → E → Y) (v : ℕ → ℕ → E → Y),
      (∀ j, @Measurable E Y _ (borel Y) (u j)) →
      (∀ j n, @Measurable E Y _ (borel Y) (v j n)) →
      (∀ j, ∀ᵐ x ∂μ, Tendsto (fun n => v j n x) atTop (𝓝 (u j x))) →
      ∀ ε : ℝ, 0 < ε → ∃ K : Set ℝ, K ⊆ E ∧ IsCompact K ∧ volume (E \ K) < ENNReal.ofReal ε ∧
        ∀ j, ContinuousOn (u j) (Subtype.val ⁻¹' K) ∧
          (∀ n, ContinuousOn (v j n) (Subtype.val ⁻¹' K)) ∧
          TendstoUniformlyOn (v j) (u j) atTop (Subtype.val ⁻¹' K)

def simultaneousReal : Prop := simultaneous ℝ
def simultaneousComplex : Prop := simultaneous ℂ

end Specs.JointAnalysis.AN03.C02_09
