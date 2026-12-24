import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import Mathlib.Order.Lattice.Nat

noncomputable section

open Filter
open scoped ENNReal

namespace YeChenExp

/-- The greatest time whose orbit minimum is at least `δ * r n`, when
that set of times is bounded. The natural supremum is zero if it is unbounded. -/
def cutoffTime (c : ℂ) (r : ℕ → ℝ) (δ : ℝ) (n : ℕ) : ℕ :=
  sSup {i : ℕ | ENNReal.ofReal (δ * r n) ≤ b c i}

/-- Recurrence guarantees a finite, attained cutoff at each positive scale and threshold. -/
theorem cutoffTime_isGreatest (c : ℂ) (r : ℕ → ℝ) (δ : ℝ) (n : ℕ)
    (hc : Recurs c) (hr : 0 < r n) (hδ : 0 < δ) :
    IsGreatest {i : ℕ | ENNReal.ofReal (δ * r n) ≤ b c i} (cutoffTime c r δ n) := by
  have hlevel : 0 < ENNReal.ofReal (δ * r n) := ENNReal.ofReal_pos.mpr (mul_pos hδ hr)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hc.eventually_lt_const hlevel)
  have hbdd : BddAbove {i : ℕ | ENNReal.ofReal (δ * r n) ≤ b c i} := by
    refine ⟨m, fun i hi => le_of_not_ge ?_⟩
    intro hmi
    exact (not_le_of_gt (hm i hmi)) hi
  have hnonempty : {i : ℕ | ENNReal.ofReal (δ * r n) ≤ b c i}.Nonempty :=
    ⟨0, by
      change ENNReal.ofReal (δ * r n) ≤ b c 0
      simp [b]⟩
  exact ⟨Nat.sSup_mem hnonempty hbdd, fun _ hi => le_csSup hbdd hi⟩

/-- The times allowed by a positive threshold form the initial segment through the cutoff. -/
theorem le_cutoffTime_iff (c : ℂ) (r : ℕ → ℝ) (δ : ℝ) (n i : ℕ)
    (hc : Recurs c) (hr : 0 < r n) (hδ : 0 < δ) :
    i ≤ cutoffTime c r δ n ↔ ENNReal.ofReal (δ * r n) ≤ b c i := by
  have hmax := cutoffTime_isGreatest c r δ n hc hr hδ
  have hlevel : ENNReal.ofReal (δ * r n) ≤ b c (cutoffTime c r δ n) := hmax.1
  constructor
  · intro hi
    rw [b, Finset.le_inf_iff]
    intro j hj
    exact hlevel.trans (Finset.inf_le (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hi⟩))
  · exact fun hi => hmax.2 hi

/-- Effectiveness is eventual domination by the cutoff for a single positive threshold. -/
theorem mem_effectiveTimes_iff_eventually_le_cutoffTime (c : ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (i : ℕ → ℕ) (hc : Recurs c) (hr : IsScale U r) :
    i ∈ effectiveTimes c U r ↔ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in freeFilter U, i n ≤ cutoffTime c r δ n := by
  change (∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n in freeFilter U, ENNReal.ofReal (δ * r n) ≤ b c (i n)) ↔ _
  refine exists_congr fun δ => and_congr_right fun hδ => eventually_congr ?_
  exact Eventually.of_forall fun n => (le_cutoffTime_iff c r δ n (i n) hc (hr.1 n) hδ).symm

end YeChenExp
