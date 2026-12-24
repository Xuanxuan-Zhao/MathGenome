import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PositiveComparison
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

open Set Filter InnerProductSpace Laplacian
open scoped Topology BigOperators

namespace YeChenExp

private theorem laplacian_nonpos_at_localMax {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hm : IsLocalMax f z) : (Δ f) z ≤ 0 := by
  have diagonal (v : ℂ) : fderiv ℝ (fderiv ℝ f) z v v ≤ 0 := by
    let line (t : ℝ) := z + t • v
    let g (t : ℝ) := f (line t)
    have hline (t : ℝ) : HasDerivAt line v t := by
      simpa [line] using ((hasDerivAt_id t).smul_const v).const_add z
    have hzero : line 0 = z := by simp [line]
    have hmax : IsLocalMax g 0 :=
      (hzero.symm ▸ hm : IsLocalMax f (line 0)).comp_continuous (hline 0).continuousAt
    have hfirst : deriv g =ᶠ[𝓝 (0 : ℝ)] fun t => fderiv ℝ f (line t) v := by
      have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (line t) :=
        ((hline 0).continuousAt : Tendsto line (𝓝 0) (𝓝 (line 0)))
          (hzero.symm ▸ hf.eventually (by simp))
      filter_upwards [hnear] with t ht
      exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
    have hsecond : HasDerivAt (fun t => fderiv ℝ f (line t) v)
        (fderiv ℝ (fderiv ℝ f) z v v) 0 := by
      have hd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
      simpa only [map_zero, add_zero, Function.comp_def] using
        (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) hzero.symm).clm_apply
          (hasDerivAt_const 0 v)
    rw [← hsecond.deriv, ← hfirst.deriv_eq]
    by_contra! hpos
    have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero
      (show ContinuousAt g 0 from hf.continuousAt.comp_of_eq (hline 0).continuousAt hzero)
    -- A simultaneous local minimum and maximum makes the line restriction locally constant.
    have hconst : g =ᶠ[𝓝 (0 : ℝ)] fun _ => g 0 := by
      filter_upwards [hmax, hmin] with t hle hge using le_antisymm hle hge
    have he := hconst.deriv.deriv_eq
    simp at he
    linarith
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 f z ![1, 1] + iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I] ≤ 0
  simp only [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  exact add_nonpos (diagonal 1) (diagonal Complex.I)

private theorem harmonicAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℝ) (z : ℂ) (h : ∀ i ∈ s, HarmonicAt (f i) z) :
    HarmonicAt (fun w => ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A strictly positive Laplacian wherever the function is positive rules out
positive values, even with bounded-above isolated punctures. -/
theorem positiveComparison : Specs.YeChenExp.PositiveComparison.positiveComparison_type := by
  classical
  intro U P u hU hbounded hP hPU hu hΔ hboundary hpuncture x hx
  by_contra! hux
  let D := U \ P
  have hD : IsOpen D := hU.sdiff hP.isClosed
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_ball (0 : ℂ) |>.mp hbounded
  have hrpos : 0 < r := lt_of_le_of_lt dist_nonneg (hr hx.1)
  -- Normalize each logarithm to be nonpositive throughout the punctured domain.
  let R := 2 * r
  let term (a w : ℂ) := Real.log ‖w - a‖ - Real.log R
  let B (w : ℂ) := ∑ a ∈ hP.toFinset, term a w
  have hterm (w : ℂ) (hw : w ∈ D) (a : ℂ) (ha : a ∈ hP.toFinset) : term a w ≤ 0 := by
    have haP := hP.mem_toFinset.mp ha
    have hd : 0 < ‖w - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem haP hw.2).symm)
    have hdist : ‖w - a‖ < R := by
      rw [← dist_eq_norm]
      have hw' : dist w 0 < r := hr hw.1
      have ha' : dist a 0 < r := hr (hPU haP)
      have ht := dist_triangle w 0 a
      rw [dist_comm 0 a] at ht
      dsimp [R]
      linarith
    exact sub_nonpos.mpr (Real.log_lt_log hd hdist).le
  have hB (w : ℂ) (hw : w ∈ D) : B w ≤ 0 :=
    Finset.sum_nonpos (hterm w hw)
  have hBharm (w : ℂ) (hw : w ∈ D) : HarmonicAt B w := by
    apply harmonicAt_finset_sum
    intro a ha
    have hne : w - a ≠ 0 :=
      sub_ne_zero.mpr (ne_of_mem_of_not_mem (hP.mem_toFinset.mp ha) hw.2).symm
    have han : AnalyticAt ℂ (fun y : ℂ => y - a) w := analyticAt_id.sub analyticAt_const
    exact (han.harmonicAt_log_norm hne).sub (harmonicAt_const _)
  let ε := u x / (1 - B x)
  have hden : 0 < 1 - B x := by linarith [hB x hx]
  have hε : 0 < ε := div_pos hux hden
  let v := u + ε • B
  have hvx : 0 < v x := by
    have he : ε * (1 - B x) = u x := (eq_div_iff hden.ne').mp rfl
    rw [mul_sub, mul_one] at he
    change 0 < u x + ε * B x
    linarith
  have hvle (w : ℂ) (hw : w ∈ D) : v w ≤ u w := by
    change u w + ε * B w ≤ u w
    linarith [mul_nonpos_of_nonneg_of_nonpos hε.le (hB w hw)]
  have hvcont : ContinuousOn v D :=
    hu.add (show ContinuousOn (ε • B) D from
      ((show HarmonicOnNhd B D from hBharm).const_smul (c := ε)).continuousOn)
  have hvpuncture (a : ℂ) (ha : a ∈ P) :
      ∀ᶠ w in 𝓝[D] a, v w < 0 := by
    obtain ⟨M, hM⟩ := hpuncture a ha
    let δ := Real.exp (Real.log R - M / ε)
    have hb : ∀ᶠ w in 𝓝[D] a, w ∈ Metric.ball a δ :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds a (Real.exp_pos _))
    filter_upwards [hM, hb, self_mem_nhdsWithin (a := a) (s := D)] with w hwM hwb hwD
    have ha' := hP.mem_toFinset.mpr ha
    have hd : 0 < ‖w - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_of_not_mem ha hwD.2).symm)
    have hl : term a w < -M / ε := by
      have hl' := (Real.log_lt_iff_lt_exp hd).mpr (show ‖w - a‖ < δ by
        simpa only [Metric.mem_ball, dist_eq_norm] using hwb)
      simpa [term, neg_div] using sub_lt_sub_right hl' (Real.log R)
    have hBa : B w ≤ term a w := by
      change (∑ b ∈ hP.toFinset, term b w) ≤ term a w
      rw [← Finset.sum_erase_add _ _ ha']
      have hsum := Finset.sum_nonpos (s := hP.toFinset.erase a)
        (fun b hb' => hterm w hwD b (Finset.mem_of_mem_erase hb'))
      linarith
    have hmul := (lt_div_iff₀ hε).mp (hBa.trans_lt hl)
    change u w + ε * B w < 0
    linarith
  -- The positive superlevel set stays away from the outer boundary and the punctures.
  let K := {w ∈ D | v x ≤ v w}
  have hxK : x ∈ K := ⟨hx, le_rfl⟩
  have hKD : K ⊆ D := fun _ hw => hw.1
  have hKU : K ⊆ U := fun _ hw => (hKD hw).1
  have hKclosed : IsClosed K := closure_subset_iff_isClosed.mp (by
    intro a ha
    have : NeBot (𝓝[K] a) := mem_closure_iff_nhdsWithin_neBot.mp ha
    have hfilter := nhdsWithin_mono a hKD
    have hmem : ∀ᶠ w in 𝓝[K] a, w ∈ K := self_mem_nhdsWithin
    have hlarge : ∀ᶠ w in 𝓝[K] a, v x ≤ v w :=
      hmem.mono fun _ hw => hw.2
    have haU : a ∈ U := by
      by_contra hnot
      have haf : a ∈ frontier U := ⟨closure_mono hKU ha, by simpa [hU.interior_eq]⟩
      have hsmall : ∀ᶠ w in 𝓝[K] a, u w < v x :=
        hfilter (hboundary a haf (v x) hvx)
      have hcompare : ∀ᶠ w in 𝓝[K] a, v w ≤ u w :=
        hmem.mono fun w hw => hvle w (hKD hw)
      obtain ⟨_, hl, hs, hc⟩ := (hlarge.and (hsmall.and hcompare)).exists
      exact (not_lt_of_ge (hl.trans hc)) hs
    have haP : a ∉ P := by
      intro haP
      have hsmall : ∀ᶠ w in 𝓝[K] a, v w < 0 := hfilter (hvpuncture a haP)
      obtain ⟨_, hl, hs⟩ := (hlarge.and hsmall).exists
      exact (not_lt_of_ge (hvx.le.trans hl)) hs
    have haD : a ∈ D := ⟨haU, haP⟩
    exact ⟨haD, ge_of_tendsto ((hvcont a haD).mono hKD) hlarge⟩)
  have hKcomp := Metric.isCompact_of_isClosed_isBounded hKclosed (hbounded.subset hKU)
  obtain ⟨m, hm, hmax⟩ := hKcomp.exists_isMaxOn ⟨x, hxK⟩ (hvcont.mono hKD)
  have hmD := hKD hm
  have hlocal : IsLocalMax v m := by
    filter_upwards [hD.mem_nhds hmD] with w hw
    by_cases hwK : v x ≤ v w
    · exact hmax (show w ∈ K from ⟨hw, hwK⟩)
    · exact (le_of_not_ge hwK).trans hm.2
  have huPos : 0 < u m := hvx.trans_le (hm.2.trans (hvle m hmD))
  obtain ⟨huDiff, huLap⟩ := hΔ m hmD huPos
  have hH : HarmonicAt (ε • B) m := (hBharm m hmD).const_smul
  have hnonpos := laplacian_nonpos_at_localMax (huDiff.add hH.1) hlocal
  change (Δ (u + ε • B)) m ≤ 0 at hnonpos
  rw [huDiff.laplacian_add hH.1, hH.2.self_of_nhds, Pi.zero_apply, add_zero] at hnonpos
  exact (not_lt_of_ge hnonpos) huLap

end YeChenExp
