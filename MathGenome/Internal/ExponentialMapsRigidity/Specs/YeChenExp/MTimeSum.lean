import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales
import Mathlib.Algebra.BigOperators.Fin

open Filter
open scoped BigOperators

namespace Specs.YeChenExp.MTimeSum

/-- Any time eventually bounded by an effective time is effective at the same scales. -/
def mem_effectiveTimes_of_le_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (i j : ℕ → ℕ),
    (∀ᶠ n in Limits.freeFilter U, i n ≤ j n) →
    j ∈ Scales.effectiveTimes c U r → i ∈ Scales.effectiveTimes c U r

/-- The pointwise sum of a fixed finite family of effective times is effective.
The family may be empty, in which case the sum is the zero time. -/
def sum_mem_effectiveTimes_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ),
    MRegime.MRegime c μ → Scales.IsScale U r →
    ∀ (k : ℕ) (i : Fin k → ℕ → ℕ),
      (∀ j, i j ∈ Scales.effectiveTimes c U r) →
      (fun n => ∑ j, i j n) ∈ Scales.effectiveTimes c U r

end Specs.YeChenExp.MTimeSum
