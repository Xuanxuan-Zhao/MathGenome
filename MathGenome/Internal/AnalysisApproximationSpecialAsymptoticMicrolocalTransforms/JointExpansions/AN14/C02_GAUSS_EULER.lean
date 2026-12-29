import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS_EULER
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GaussEndpoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EulerGaussIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open Complex Filter Topology Set Metric
namespace JointExpansions.AN14

theorem gaussEulerIntegralAndValue : Specs.gaussEulerIntegralAndValue :=
  ⟨gaussF_euler, gaussEndpoint⟩

namespace Pfaff
open EulerIntegral
variable {z : ℂ}

lemma nz (hz : z ∈ gaussDomain) : z - 1 ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp (slitPlane_ne_zero hz)))

lemma one_sub (hz : z ∈ gaussDomain) : 1-z/(z-1) = (1-z)⁻¹ := by
  rw [← neg_sub 1 z, div_neg]
  have h : 1-z ≠ 0 := slitPlane_ne_zero hz
  field_simp
  ring

lemma maps (hz : z ∈ gaussDomain) : z/(z-1) ∈ gaussDomain := by
  change 1-z/(z-1) ∈ slitPlane
  rw [one_sub hz, mem_slitPlane_iff, inv_re, inv_im]
  have h := normSq_pos.mpr (slitPlane_ne_zero hz)
  exact Or.imp (fun e => div_pos e h) (fun e => div_ne_zero (neg_ne_zero.mpr e) h.ne') hz

lemma invol (hz : z ∈ gaussDomain) : z/(z-1)/(z/(z-1)-1) = z := by
  rw [div_eq_iff (nz (maps hz))]
  have := nz hz
  field_simp
  ring

lemma kernel (a : ℂ) {x t : ℝ} (hx : x < 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-(x:ℂ)*↑(1-t)) ^ (-a) =
    (1-(x:ℂ)) ^ (-a) * (1-((x:ℂ)/(x-1))*t) ^ (-a) := by
  have h : 0 < 1-x/(x-1)*t := ofReal_mem_slitPlane.mp (by
    push_cast
    exact slit (maps (realDomain hx)) ht)
  have e := mul_cpow_ofReal_nonneg (sub_nonneg.mpr hx.le) h.le (-a)
  push_cast at e
  rw [← e]
  congr 1
  have := nz (realDomain hx)
  push_cast
  field_simp
  ring

lemma real_eq (a b c : ℂ) (hb : 0 < b.re) (hc : b.re < c.re)
    {x : ℝ} (hx : x < 1) :
    gaussF a b c x = (1-(x:ℂ)) ^ (-a) * gaussF a (c-b) c (x/(x-1)) := by
  have hz := realDomain hx
  have hd : 0 < (c-b).re := sub_pos.mpr hc
  have he : (c-b).re < c.re := sub_lt_self _ hb
  rw [(gaussF_euler a b c hb hc _ hz).2,
    (gaussF_euler a (c-b) c hd he _ (maps hz)).2, sub_sub_cancel,
    mul_comm (Gamma (c-b)), mul_left_comm ((1-(x:ℂ)) ^ (-a)),
    ← intervalIntegral.integral_const_mul ((1-(x:ℂ)) ^ (-a))]
  congr 1
  let f := fun t : ℝ => (t:ℂ) ^ (b-1) * (1-(t:ℂ)) ^ (c-b-1) * (1-(x:ℂ)*t) ^ (-a)
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1
  rw [sub_self, sub_zero] at flip
  refine flip.symm.trans ?_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  dsimp [f]
  rw [kernel a hx ht, ofReal_sub, ofReal_one, sub_sub_cancel]
  ring

lemma on_strip (a b c : ℂ) (hb : 0 < b.re) (hc : b.re < c.re)
    (hz : z ∈ gaussDomain) :
    gaussF a b c z = (1-z) ^ (-a) * gaussF a (c-b) c (z/(z-1)) := by
  have h := posAllowed (hb.trans hc)
  let g := fun w : ℂ => (1-w) ^ (-a) * gaussF a (c-b) c (w/(w-1))
  have dg : DifferentiableOn ℂ g gaussDomain := by
    intro w hw
    have d : DifferentiableAt ℂ (fun u : ℂ => u/(u-1)) w :=
      differentiableAt_id.div (differentiableAt_id.sub_const _) (nz hw)
    exact (((differentiableAt_const (1:ℂ) |>.sub differentiableAt_id).cpow_const
      (c := -a) hw).mul
      ((gaussF_solution a (c-b) c h _ (maps hw)).1.differentiableAt.comp w d)).differentiableWithinAt
  have op : IsOpen gaussDomain := isOpen_slitPlane.preimage
    (show Continuous (fun w : ℂ => 1-w) by fun_prop)
  have h0 : (0:ℂ) ∈ gaussDomain := by simp [gaussDomain]
  have eg : g =ᶠ[𝓝 0] gaussF a b c := by
    apply ((dg.analyticOnNhd op _ h0).frequently_eq_iff_eventually_eq
      (gaussF_solution a b c h _ h0).1).mp
    intro hn
    have hn' := eventually_nhdsWithin_iff.mp hn
    have ht : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
      simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    obtain ⟨x,hx,hlt,hne⟩ := (hp.and (hl.and (ht.eventually hn'))).exists
    exact hne (by simp [ne_of_gt (show 0 < x from hx)]) (real_eq a b c hb hc hlt).symm
  refine ((gaussF_continuation.2 (a,b,c) h).2 g dg (eg.trans ?_) hz).symm
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
  exact (gaussF_continuation.2 (a,b,c) h).1 w (by simpa using hw)

lemma lineDiff (a : ℂ) (hz : z ∈ gaussDomain) {B C : ℂ → ℂ}
    (hb : Differentiable ℂ B) (hc : Differentiable ℂ C) :
    Differentiable ℂ (fun u => regGaussF a (B u) (C u) z) := by
  intro u
  exact (regGaussF_continuation.1 (a,B u,C u) trivial z hz).comp u
    (show DifferentiableAt ℂ (fun v => ((a,B v,C v),z)) u by fun_prop)

-- Continue along a complex line from (1,2), after removing the gamma factor.
lemma regularized (a b c : ℂ) (hz : z ∈ gaussDomain) :
    regGaussF a b c z = (1-z) ^ (-a) * regGaussF a (c-b) c (z/(z-1)) := by
  let B := fun u : ℂ => 1 + u*(b-1)
  let C := fun u : ℂ => 2 + u*(c-2)
  have db : Differentiable ℂ B := by unfold B; fun_prop
  have dc : Differentiable ℂ C := by unfold C; fun_prop
  have df := lineDiff a hz db dc
  have dg := (lineDiff a (maps hz) (dc.sub db) dc).const_mul ((1-z) ^ (-a))
  have hv : ∀ᶠ u in 𝓝 (0:ℂ), 0 < (B u).re ∧ (B u).re < (C u).re := by
    have ob := continuous_re.comp db.continuous
    have oc := continuous_re.comp dc.continuous
    exact ((isOpen_lt continuous_const ob).inter (isOpen_lt ob oc)).mem_nhds
      (by simp [B,C])
  have e := df.differentiableOn.analyticOnNhd isOpen_univ |>.eq_of_eventuallyEq
    (dg.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 0) (by
      filter_upwards [hv] with u hu
      have h := posAllowed (hu.1.trans hu.2)
      change regGaussF a (B u) (C u) z =
        (1-z) ^ (-a) * regGaussF a (C u-B u) (C u) (z/(z-1))
      rw [← gaussF_div_gamma _ _ _ h _ hz, ← gaussF_div_gamma _ _ _ h _ (maps hz),
        on_strip a _ _ hu.1 hu.2 hz, mul_div_assoc])
  simpa [B,C] using congrFun e 1

lemma symmetry (a b c : ℂ) (hc : allowed c) (hz : z ∈ gaussDomain) :
    gaussF a b c z = gaussF b a c z := by
  refine (gaussF_continuation.2 (b,a,c) hc).2 (gaussF a b c)
    (fun w hw => (gaussF_solution a b c hc w hw).1.differentiableAt.differentiableWithinAt) ?_ hz
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
  have h : ‖w‖ < 1 := by simpa using hw
  refine Eq.trans ?_ ((gaussF_continuation.2 (b,a,c) hc).1 w h)
  apply (gaussF_disk a b c w hc h).unique
  simpa only [gaussCoeff, mul_comm (rising b _) (rising a _)] using gaussF_disk b a c w hc h

end Pfaff

theorem gaussF_pfaff : Specs.gaussF_pfaff := by
  intro a b c hc z hz
  have e := Pfaff.regularized a b c hz
  rw [← gaussF_div_gamma _ _ _ hc _ hz, ← gaussF_div_gamma _ _ _ hc _ (Pfaff.maps hz),
    ← mul_div_assoc] at e
  exact (div_left_inj' (Gamma_ne_zero hc)).mp e

theorem gaussF_eulerTransform : Specs.gaussF_eulerTransform := by
  intro a b c hc z hz
  have hw := Pfaff.maps hz
  rw [gaussF_pfaff a b c hc z hz, Pfaff.symmetry a (c-b) c hc hw,
    gaussF_pfaff (c-b) a c hc _ hw, Pfaff.invol hz, Pfaff.one_sub hz,
    Pfaff.symmetry (c-b) (c-a) c hc hz, inv_cpow _ _ (slitPlane_arg_ne_pi hz),
    ← cpow_neg, neg_neg, ← mul_assoc, ← cpow_add _ _ (slitPlane_ne_zero hz),
    show -a + (c-b) = c-a-b by ring]

end JointExpansions.AN14
