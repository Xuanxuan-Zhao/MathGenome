import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales
import Mathlib.Order.Lattice.Nat

noncomputable section

open Filter
open scoped ENNReal

namespace Specs.YeChenExp.MRescale

abbrev cutoffTime_type := ℂ → (ℕ → ℝ) → ℝ → ℕ → ℕ

/-- The pointwise cutoff for the orbit minimum at level `δ * r n`.
The natural-number supremum defaults to zero on an unbounded set. -/
def cutoffTime : cutoffTime_type := fun c r δ n =>
  sSup {i : ℕ | ENNReal.ofReal (δ * r n) ≤ Exp.b c i}

def cutoffTime_isGreatest_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (δ : ℝ) (n : ℕ),
    Exp.Recurs c → 0 < r n → 0 < δ →
      IsGreatest {i : ℕ | ENNReal.ofReal (δ * r n) ≤ Exp.b c i} (cutoffTime c r δ n)

def le_cutoffTime_iff_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (δ : ℝ) (n i : ℕ),
    Exp.Recurs c → 0 < r n → 0 < δ →
      (i ≤ cutoffTime c r δ n ↔ ENNReal.ofReal (δ * r n) ≤ Exp.b c i)

def mem_effectiveTimes_iff_eventually_le_cutoffTime_type : Prop :=
  ∀ (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (i : ℕ → ℕ),
    Exp.Recurs c → Scales.IsScale U r →
      (i ∈ Scales.effectiveTimes c U r ↔
        ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in Limits.freeFilter U, i n ≤ cutoffTime c r δ n)

end Specs.YeChenExp.MRescale
