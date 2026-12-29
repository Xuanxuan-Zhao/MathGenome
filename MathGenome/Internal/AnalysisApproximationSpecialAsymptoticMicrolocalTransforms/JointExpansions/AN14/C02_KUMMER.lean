import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_KUMMER
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.KummerSeries
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.TricomiIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Complex Filter Topology Set
namespace JointExpansions.AN14
noncomputable section

private lemma flatLimit {f g : ℝ → ℂ} {d : ℂ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 d))
    (hd : ∀ᶠ x in atTop, HasDerivAt f (g x) x) : d = 0 := by
  by_contra h
  have hp := norm_pos_iff.mpr h
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hd.and
    ((Metric.tendsto_nhds.1 hg _ (show 0 < ‖d‖ / 2 by positivity))))
  have ht : Tendsto (fun x => (f (x+1) - ↑(x+1 : ℝ)*d) - (f x - ↑x*d)) atTop (𝓝 (-d)) := by
    have hh := ((hf.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hf).sub
      (tendsto_const_nhds (x := d))
    simp only [sub_zero, zero_sub] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    simp
    ring
  have hh : ‖-d‖ ≤ ‖d‖ / 2 := by
    apply le_of_tendsto ht.norm
    filter_upwards [eventually_ge_atTop m] with x hx
    have hb := (convex_Ici m).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => f t - ↑t*d) (f' := fun t => g t - d)
      (fun t h => ((hm t h).1.sub (by simpa using
        ((hasDerivAt_id' (t : ℂ)).comp_ofReal.mul_const d))).hasDerivWithinAt)
      (fun t h => by simpa [dist_eq_norm] using (hm t h).2.le)
      (show x ∈ Ici m from hx) (show x+1 ∈ Ici m from by simp; linarith)
    simpa using hb
  rw [norm_neg] at hh
  linarith

private def wt (c z : ℂ) := z ^ c * exp (-z)

private lemma dwt {z : ℂ} (hz : 0 < z.re) (c : ℂ) :
    HasDerivAt (wt c) (wt c z * (c / z - 1)) z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  convert ((hasDerivAt_id' z).cpow_const (c := c) (Or.inl hz)).mul
    (hasDerivAt_id' z).neg.cexp using 1 <;> try rfl
  simp only [Pi.neg_apply, wt, cpow_sub _ _ hn, cpow_one]
  ring

private lemma wt_zero (c : ℂ) : Tendsto (fun t : ℝ => wt c t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c.re 1 one_pos).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [wt, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]

private lemma constOn {s : Set ℂ} (hs : Convex ℝ s) {f : ℂ → ℂ}
    (hd : ∀ z ∈ s, HasDerivAt f 0 z) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => 0)
    (fun z hz => (hd z hz).hasDerivWithinAt) (fun _ _ => le_rfl) hy hx
  simpa [sub_eq_zero] using h

private abbrev H := {z : ℂ | 0 < z.re}
private lemma opH : IsOpen H := isOpen_lt continuous_const continuous_re

private lemma abel {a b : ℂ} {u y : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u H) (hy : DifferentiableOn ℂ y H)
    (eu : ∀ z ∈ H, kummerOperator a b u z = 0)
    (ey : ∀ z ∈ H, kummerOperator a b y z = 0) :
    ∃ d, ∀ z ∈ H, wt b z * wronskian u y z = d := by
  refine ⟨wt b 1 * wronskian u y 1, fun z hz =>
    constOn (f := fun w => wt b w * wronskian u y w) (convex_halfSpace_re_gt 0)
      ?_ hz (by simp)⟩
  intro w hw
  have hn : w ≠ 0 := by rintro rfl; simp at hw
  have h := opH.mem_nhds hw
  have dh := (dwt hw b).mul ((((hu w hw).differentiableAt h).hasDerivAt.mul
    (((hy.deriv opH) w hw).differentiableAt h).hasDerivAt).sub
    ((((hu.deriv opH) w hw).differentiableAt h).hasDerivAt.mul
    ((hy w hw).differentiableAt h).hasDerivAt))
  convert dh using 1 <;> try rfl
  have e := eu w hw
  have g := ey w hw
  unfold kummerOperator at e g
  simp only [Pi.sub_apply, Pi.mul_apply]
  field_simp
  linear_combination wt b w * y w * e - wt b w * u w * g

private lemma scaled {a b d z : ℂ} {u y : ℂ → ℂ}
    (hu : DifferentiableAt ℂ u z) (hy : DifferentiableAt ℂ y z)
    (hz : 0 < z.re) (hn : u z ≠ 0) (hw : wt b z * wronskian u y z = d) :
    HasDerivAt (fun w => wt (b-a-a) w * (y w / u w))
      (wt (b-a-a) z * ((b-a-a)/z - 1) * (y z / u z) + d / (z^a * u z)^2) z := by
  have h : z ≠ 0 := by rintro rfl; simp at hz
  have hp : z ^ a ≠ 0 := cpow_ne_zero_iff.mpr (.inl h)
  convert (dwt hz (b-a-a)).mul (hy.hasDerivAt.div hu.hasDerivAt hn) using 1 <;> try rfl
  rw [← hw]
  simp only [Pi.div_apply, wt, cpow_sub _ _ h, wronskian]
  field_simp

private lemma vanishing {a b d : ℂ} {u y : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u H) (hy : DifferentiableOn ℂ y H)
    (lu : Tendsto (fun x : ℝ => (x : ℂ)^a * u x) atTop (𝓝 1))
    (ly : Tendsto (fun x : ℝ => (x : ℂ)^a * y x) atTop (𝓝 1))
    (hw : ∀ z ∈ H, wt b z * wronskian u y z = d) : d = 0 := by
  have he := lu.eventually_ne one_ne_zero
  have hq : Tendsto (fun x : ℝ => y x / u x) atTop (𝓝 1) := by
    have h := ly.div lu one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [he] with x hx
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul hx)
  let c := b-a-a
  have hi : Tendsto (fun x : ℝ => c / (x : ℂ) - 1) atTop (𝓝 (0-1)) := by
    have h := (tendsto_const_nhds (x := c)).mul
      (continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    simpa [Function.comp_def, div_eq_mul_inv] using h.sub_const 1
  have hf := (wt_zero c).mul hq
  have hg := (((wt_zero c).mul hi).mul hq).add
    ((tendsto_const_nhds (x := d)).div (lu.pow 2) (by simp))
  simp only [zero_mul, zero_add, one_pow, div_one] at hf hg
  refine flatLimit hf hg ?_
  filter_upwards [he, eventually_gt_atTop (0:ℝ)] with x hx ht
  have hz : (x : ℂ) ∈ H := ht
  exact (scaled (a := a) ((hu _ hz).differentiableAt (opH.mem_nhds hz))
    ((hy _ hz).differentiableAt (opH.mem_nhds hz)) ht (right_ne_zero_of_mul hx)
    (hw _ hz)).comp_ofReal

private lemma proportional {u y : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u H) (hy : DifferentiableOn ℂ y H)
    (hw : ∀ z ∈ H, wronskian u y z = 0)
    {x : ℂ} (hx : x ∈ H) (hn : u x ≠ 0) :
    EqOn y (fun z => y x / u x * u z) H := by
  have h := ((hu x hx).differentiableAt (opH.mem_nhds hx)).continuousAt.eventually_ne hn
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (opH.mem_nhds hx) h)
  have hball : ∀ z ∈ Metric.ball x r, HasDerivAt (fun w => y w / u w) 0 z := by
    intro z hz
    obtain ⟨hz', hn'⟩ := hs hz
    have hm := opH.mem_nhds hz'
    convert ((hy z hz').differentiableAt hm).hasDerivAt.div
      ((hu z hz').differentiableAt hm).hasDerivAt hn' using 1 <;> try rfl
    have e := hw z hz'
    unfold wronskian at e
    rw [mul_comm (deriv y z), mul_comm (y z), e, zero_div]
  apply (hy.analyticOnNhd opH).eqOn_of_preconnected_of_eventuallyEq
    ((hu.const_mul (y x / u x)).analyticOnNhd opH)
    (convex_halfSpace_re_gt 0).isPreconnected hx
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  exact (div_eq_iff (hs hz).2).mp (constOn (convex_ball x r) hball hz (Metric.mem_ball_self hr))

theorem tricomi_unique : Specs.tricomi_unique := by
  intro a b ha y hy ey ly
  let u := tricomiU a b
  have hu : DifferentiableOn ℂ u H := by
    intro z hz
    have hp : DifferentiableAt ℂ (fun w : ℂ => (a,b,w)) z :=
      (differentiableAt_const a).prodMk ((differentiableAt_const b).prodMk differentiableAt_id)
    have h := (tricomi_holomorphic a b z ha hz).comp (f := fun w : ℂ => (a,b,w)) z hp
    exact h.differentiableWithinAt
  have lu := tricomi_normalization a b ha
  obtain ⟨d, hw⟩ := abel (a := a) (b := b) hu hy (fun z hz => tricomi_equation a b z ha hz) ey
  have hd := vanishing hu hy lu ly hw
  have hw0 : ∀ z ∈ H, wronskian u y z = 0 := by
    intro z hz
    have hn : z ≠ 0 := by rintro rfl; simp [H] at hz
    have hp : wt b z ≠ 0 :=
      mul_ne_zero (cpow_ne_zero_iff.mpr (.inl hn)) (exp_ne_zero _)
    exact (mul_eq_zero.mp ((hw z hz).trans hd)).resolve_left hp
  obtain ⟨x, hx, hn⟩ := ((eventually_gt_atTop (0:ℝ)).and (lu.eventually_ne one_ne_zero)).exists
  have he := proportional hu hy hw0 (x := x) hx (right_ne_zero_of_mul hn)
  let k := y x / u x
  have hk : Tendsto (fun t : ℝ => (t : ℂ)^a * y t) atTop (𝓝 (k * 1)) := by
    refine (lu.const_mul k).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change k * ((t : ℂ)^a * u t) = (t : ℂ)^a * y t
    rw [he (show (t : ℂ) ∈ H from ht)]
    dsimp [k]
    ring
  have hk1 : k = 1 := by simpa using tendsto_nhds_unique hk ly
  intro z hz
  exact (he hz).trans (show k * u z = u z by rw [hk1, one_mul])

theorem normalized_kummer_integrals : Specs.normalized_kummer_integrals :=
  ⟨kummer_normal, kummer_solution, kummer_unique, kummer_euler,
   tricomi_integrable, tricomi_holomorphic, tricomi_equation, tricomi_normalization,
   tricomi_unique⟩

end
end JointExpansions.AN14
