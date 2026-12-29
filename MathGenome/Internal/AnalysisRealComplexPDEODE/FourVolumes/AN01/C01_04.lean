import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C01_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CutRecursion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.C01_03
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter
open scoped Topology

namespace FourVolumes.AN01

theorem rationalCutBisection : Specs.FourVolumes.AN01.rationalCutBisection := by
  intro L a b down ha hb
  obtain ⟨l, u, h₀, h₁, h⟩ := cutRecursion L a b down ha hb
  have len (n : ℕ) : (u n : ℝ) - (l n : ℝ) =
      (1/2 : ℝ)^n * ((b : ℝ) - (a : ℝ)) := by
    rw [← Rat.cast_sub, (h n).2.2.2.2.2.1]
    push_cast
    all_goals norm_num
  have shrink : Tendsto (fun n => (u n : ℝ) - (l n : ℝ)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa only [len, zero_mul] using hp.mul_const ((b : ℝ) - (a : ℝ))
  have ne (n : ℕ) : (Icc (l n : ℝ) (u n : ℝ)).Nonempty :=
    nonempty_Icc.mpr (by exact_mod_cast (h n).2.2.1.le)
  have nest (n : ℕ) : Icc (l (n+1) : ℝ) (u (n+1) : ℝ) ⊆ Icc (l n : ℝ) (u n : ℝ) :=
    Icc_subset_Icc (by exact_mod_cast (h n).2.2.2.1) (by exact_mod_cast (h n).2.2.2.2.1)
  obtain ⟨s, hs⟩ := (nestedIntervalPrinciple _ _ ne nest).2 shrink
  have inside (n : ℕ) : s ∈ Icc (l n : ℝ) (u n : ℝ) :=
    mem_iInter.mp (show s ∈ ⋂ i, Icc (l i : ℝ) (u i : ℝ) by rw [hs]; simp) n
  have unique (x : ℝ) (hx : ∀ n, x ∈ Icc (l n : ℝ) (u n : ℝ)) : x = s := by
    have hm := mem_iInter.mpr hx
    rwa [hs, mem_singleton_iff] at hm
  -- Clipping a bound to s places it in every interval.
  have least (x : ℝ) (hx : ∀ n, (l n : ℝ) ≤ x) : s ≤ x :=
    min_eq_right_iff.mp (unique (min x s) fun n =>
      ⟨le_min (hx n) (inside n).1, (min_le_right _ _).trans (inside n).2⟩)
  have upper : L ⊆ {q : ℚ | (q : ℝ) ≤ s} := by
    intro q hq
    change (q : ℝ) ≤ s
    apply max_eq_right_iff.mp
    apply unique (max (q : ℝ) s)
    intro n
    have hu : q ≤ u n := le_of_not_gt fun e => (h n).2.1 (down hq e)
    exact ⟨(inside n).1.trans (le_max_right _ _), max_le (by exact_mod_cast hu) (inside n).2⟩
  have lower : {q : ℚ | (q : ℝ) < s} ⊆ L := by
    intro q hq
    by_contra hq'
    apply not_le.mpr (show (q : ℝ) < s from hq)
    apply least
    intro n
    have hl : l n ≤ q := le_of_not_gt fun e => hq' (down (h n).1 e)
    exact_mod_cast hl
  refine ⟨l, u, s, h₀, h₁, h, hs, ⟨?_, ?_⟩, lower, upper, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact upper hq
  · intro x hx
    exact least x fun n => hx ⟨l n, (h n).1, rfl⟩
  · intro noGreatest
    refine Subset.antisymm lower ?_
    intro q hq
    refine lt_of_le_of_ne (show (q : ℝ) ≤ s from upper hq) ?_
    intro eq
    apply noGreatest
    refine ⟨q, hq, ?_⟩
    intro r hr
    have hle : (r : ℝ) ≤ (q : ℝ) := eq.symm ▸ (show (r : ℝ) ≤ s from upper hr)
    exact_mod_cast hle
  · intro n
    have half : (1/2 : ℝ)^(n+1) * ((b : ℝ) - (a : ℝ)) =
        ((u n : ℝ) - (l n : ℝ)) / 2 := by
      rw [len, pow_succ]
      ring
    rw [half, abs_le]
    constructor <;> linarith only [(inside n).1, (inside n).2]

end FourVolumes.AN01
