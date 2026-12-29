import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U177.Main
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch08.Continuous
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch09.FtcSecond
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace NotesR057.D03.U177
open SingleVariableAnalysis SingleVariableAnalysis.Riemann
open SingleVariableAnalysis.Riemann.Improper Real Filter

/-- R057-D03-177. Two cofinal families of extrema exclude a finite limit. -/
theorem cosine_oscillation : Specs.NotesR057.D03.U177.cosineOscillation := by
  unfold Specs.NotesR057.D03.U177.cosineOscillation
  intro p q
  have h : RightRegular .real cos 0 ⊤ := by
    refine ⟨WithTop.coe_lt_top _, fun t => real_continuous_integrable cos t.property.1.le ?_⟩
    exact fun x _ => (relativeContinuousAt_within_iff _ _ _).mpr
      (continuous_cos.continuousWithinAt)
  refine ⟨h, ?_⟩
  intro H
  have formula (t : RightIndex 0 ⊤) : H t = sin t.val := by
    exact (real_ftc_second sin cos 0 t.val t.property.1.le continuous_sin.continuousOn
      (fun x _ => hasDerivAt_sin x) (h.2 t)).trans (by rw [sin_zero, sub_zero])
  have bound (t) : |H t| ≤ 1 := by rw [formula]; exact abs_sin_le_one _
  have periods : Tendsto (fun k : ℕ => (k : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hp : Tendsto (fun k => (p k).val) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left (show 0 ≤ π / 2 by positivity)) periods
  have hq : Tendsto (fun k => (q k).val) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left (show 0 ≤ 3 * π / 2 by positivity)) periods
  have vp (k) : H (p k) = 1 := by
    rw [formula]
    exact (sin_add_nat_mul_two_pi (π / 2) k).trans sin_pi_div_two
  have vq (k) : H (q k) = -1 := by
    rw [formula]
    apply (sin_add_nat_mul_two_pi (3 * π / 2) k).trans
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  refine ⟨formula, bound, hp, hq, vp, vq, ?_, ?_, ?_, ?_⟩
  · rintro ⟨L, _, hl⟩
    obtain ⟨r, hr⟩ := hl 1 one_pos
    obtain ⟨i, hi⟩ := (hp.eventually (eventually_gt_atTop r.val)).exists
    obtain ⟨j, hj⟩ := (hq.eventually (eventually_gt_atTop r.val)).exists
    have a : dist (H (p i)) (show ℝ from L) < 1 := hr _ hi
    have b : dist (H (q j)) (show ℝ from L) < 1 := hr _ hj
    rw [vp, Real.dist_eq, abs_lt] at a
    rw [vq, Real.dist_eq, abs_lt] at b
    linarith
  · rintro ⟨_, hd⟩
    obtain ⟨r, hr⟩ := hd 1
    obtain ⟨t, ht, _⟩ := right_later r r
    exact (not_lt_of_ge (abs_le.mp (bound t)).2) (hr t ht)
  · rintro ⟨_, hd⟩
    obtain ⟨r, hr⟩ := hd (-1)
    obtain ⟨t, ht, _⟩ := right_later r r
    exact (not_lt_of_ge (abs_le.mp (bound t)).1) (hr t ht)
  · rintro ⟨_, hd⟩
    obtain ⟨r, hr⟩ := hd 1
    obtain ⟨t, ht, _⟩ := right_later r r
    have hn : 1 < ‖H t‖ := hr t ht
    rw [Real.norm_eq_abs] at hn
    exact (not_lt_of_ge (bound t)) hn

end NotesR057.D03.U177
