import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CoshK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CoshSolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_BESSEL_SECOND
import Mathlib.Analysis.Analytic.IsolatedZeros
import Batteries.Tactic.OpenPrivate

open Complex Filter Set MeasureTheory
open scoped Topology Real
noncomputable section
namespace JointExpansions.AN14
namespace CoshIdentification
open private Joint Joint.arg Joint.ord iJoint kJoint regular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval

private def H := {z : ℂ | 0 < z.re}
private lemma op : IsOpen H := isOpen_lt continuous_const continuous_re
private lemma sl {z : ℂ} (hz : z ∈ H) : z ∈ slitPlane := Or.inl hz

private def Sol (ν : ℂ) (f : ℂ → ℂ) :=
  DifferentiableOn ℂ f H ∧ ∀ z ∈ H,
    z^2 * deriv (deriv f) z + z * deriv f z - (z^2 + ν^2) * f z = 0

private lemma constantW {ν : ℂ} {f g : ℂ → ℂ} (hf : Sol ν f) (hg : Sol ν g) :
    ∃ c, ∀ z ∈ H, z * wronskian f g z = c := by
  have hd (z : ℂ) (hz : z ∈ H) :
      HasDerivAt (fun w => w * wronskian f g w) 0 z := by
    have hm := op.mem_nhds hz
    have df := (hf.1.differentiableAt hm).hasDerivAt
    have dg := (hg.1.differentiableAt hm).hasDerivAt
    have ddf := ((hf.1.deriv op).differentiableAt hm).hasDerivAt
    have ddg := ((hg.1.deriv op).differentiableAt hm).hasDerivAt
    convert (hasDerivAt_id' z).fun_mul ((df.fun_mul ddg).fun_sub (ddf.fun_mul dg)) using 1
    · rfl
    apply mul_left_cancel₀ (slitPlane_ne_zero (sl hz))
    linear_combination g z * hf.2 z hz - f z * hg.2 z hz
  exact op.exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 0).isPreconnected
    (f := fun w => w * wronskian f g w)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv)

private lemma W (ν z : ℂ) (hz : z ∈ H) :
    z * wronskian (besselI ν) (besselK ν) z = -1 := by
  rw [(bessel_second.2.2.2.2.2.1 ν z (sl hz)).2.1]
  field_simp [slitPlane_ne_zero (sl hz)]

-- Scaled Wronskians give both coefficients without dividing by either solution.
private lemma expand (ν : ℂ) : ∃ a b : ℂ, ∀ z ∈ H,
    coshSolution ν z = a * besselI ν z + b * besselK ν z := by
  have hi : Sol ν (besselI ν) := ⟨(Joint.arg iJoint ν).mono (fun _ => sl),
    fun z hz => (first_ode ν z (sl hz)).2⟩
  have hk : Sol ν (besselK ν) := ⟨(Joint.arg kJoint ν).mono (fun _ => sl),
    fun z hz => (second_ode ν z (sl hz)).2⟩
  have hl : Sol ν (coshSolution ν) := ⟨fun z hz =>
    ((coshSolution_holomorphic ν z hz).comp z (f := fun w => (ν,w))
      (by fun_prop)).differentiableWithinAt, coshSolution_equation ν⟩
  obtain ⟨a,ha⟩ := constantW hk hl
  obtain ⟨b,hb⟩ := constantW hl hi
  refine ⟨a,b,fun z hz => ?_⟩
  rw [← ha z hz, ← hb z hz]
  have h := W ν z hz
  unfold wronskian at *
  linear_combination coshSolution ν z * h

private lemma approach : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (ne_of_gt hx)

private lemma normalized (v : ℝ) (hv : 0 < v) (hs : orderSin v ≠ 0) :
    ∃ a : ℂ, ∀ z ∈ H, coshSolution v z - besselK v z = a * besselI v z := by
  obtain ⟨a,b,e⟩ := expand v
  have core (u : ℂ) : Tendsto (fun x : ℝ => cylinderCore 1 u x)
      (𝓝[>] 0) (𝓝 (1 / Gamma (1 + u))) := by
    rw [← (cylinder_core 1 u).2.1]
    exact ((cylinder_core 1 u).1 0 trivial).continuousAt.tendsto.comp
      (approach.mono_right nhdsWithin_le_nhds)
  have tp : Tendsto (fun x : ℝ => (↑(x ^ v : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have t := continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuousAt_rpow_const 0 v (.inr hv.le)).tendsto
    simpa [Real.zero_rpow hv.ne', Function.comp_def] using
      t.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  let d : ℂ := ↑((2 : ℝ)^v)
  have hd : d ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have p (x : ℝ) (hx : 0 < x) : ((x : ℂ)/2)^(v : ℂ) = ↑(x^v : ℝ) / d := by
    rw [← ofReal_ofNat (n := 2), ← ofReal_div, ← ofReal_cpow (by positivity),
      Real.div_rpow hx.le (by norm_num), ofReal_div]
  have ti : Tendsto (fun x : ℝ => ↑(x^v : ℝ) * besselI v x) (𝓝[>] 0) (𝓝 0) := by
    have t := tp.mul ((tp.div_const d).mul (core v))
    simp only [zero_div, zero_mul] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [besselI, p x hx]
  have tm : Tendsto (fun x : ℝ => ↑(x^v : ℝ) * besselI (-↑v) x) (𝓝[>] 0)
      (𝓝 (d * (1 / Gamma (1 - v)))) := by
    rw [sub_eq_add_neg]
    apply ((core (-↑v)).const_mul d).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hn : (↑(x^v : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    rw [besselI, cpow_neg, p x hx']
    field_simp
  let c : ℂ := ↑((2 : ℝ)^(v-1) * Real.Gamma v)
  have hc : c ≠ 0 := ofReal_ne_zero.mpr
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos hv)).ne'
  have tk : Tendsto (fun x : ℝ => ↑(x^v : ℝ) * besselK v x) (𝓝[>] 0) (𝓝 c) := by
    have hg := Gamma_mul_Gamma_one_sub (v : ℂ)
    change Gamma ↑v * Gamma (1 - ↑v) = ↑π / orderSin ↑v at hg
    have hn : Gamma (1 - ↑v) ≠ 0 := right_ne_zero_of_mul
      (hg ▸ (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hs) : Gamma ↑v * Gamma (1 - ↑v) ≠ 0)
    have ec : c = π / (2 * orderSin ↑v) * (d * (1 / Gamma (1 - ↑v)) - 0) := by
      unfold c d
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one, ofReal_mul,
        ofReal_div, ofReal_ofNat, ← Gamma_ofReal, show (π : ℂ) / (2 * orderSin ↑v) =
          (π / orderSin ↑v) / 2 by ring, ← hg]
      field_simp
      ring
    rw [ec]
    apply ((tm.sub ti).const_mul _).congr'
    filter_upwards with x
    simp only [besselK, orderQuot, ite_eq_right hs, kNum]
    ring
  have eb : c = a * 0 + b * c := by
    apply tendsto_nhds_unique_of_eventuallyEq (coshSolution_limit v hv)
      ((ti.const_mul a).add (tk.const_mul b))
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [e x (show 0 < (x : ℂ).re from hx)]
    ring
  rw [mul_zero, zero_add] at eb
  have hb := mul_right_cancel₀ hc (eb.symm.trans (one_mul c).symm)
  exact ⟨a, fun z hz => by rw [e z hz, hb, one_mul, add_sub_cancel_right]⟩

private def diff (ν z : ℂ) := coshSolution ν z - besselK ν z

private lemma entire {z : ℂ} (hz : z ∈ H) :
    Differentiable ℂ (fun ν => diff ν z) := by
  have h : Differentiable ℂ (fun ν => coshSolution ν z) := fun ν =>
    (coshSolution_holomorphic ν z hz).comp ν (f := fun w => (w,z)) (by fun_prop)
  exact h.sub (Joint.ord kJoint (sl hz))

-- Continue a two-point identity so the unknown coefficient drops out.
private lemma crossI (ν : ℂ) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    diff ν z * besselI ν w = diff ν w * besselI ν z := by
  have an {s t : ℂ} (hs : s ∈ H) (ht : t ∈ H) :
      AnalyticOnNhd ℂ (fun u => diff u s * besselI u t) univ :=
    fun u _ => ((entire hs).mul (Joint.ord iJoint (sl ht))).analyticAt u
  refine congrFun ((an hz hw).eq_of_frequently_eq (z₀ := 0) (an hw hz) ?_) ν
  by_contra h
  obtain ⟨v,hv,hs,hn⟩ := (eventually_mem_nhdsWithin.and
    ((approach.eventually (regular 0)).and (approach.eventually (not_frequently.mp h)))).exists
  obtain ⟨a,ha⟩ := normalized v hv hs
  apply hn
  unfold diff
  rw [ha z hz, ha w hw]
  ring

private lemma crossK (ν : ℂ) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    diff ν z * besselK ν w = diff ν w * besselK ν z := by
  have ct {s t : ℂ} (hs : s ∈ H) (ht : t ∈ H) :
      Tendsto (fun u => diff u s * besselK u t) (𝓝[≠] ν) (𝓝 (diff ν s * besselK ν t)) :=
    (((entire hs).mul (Joint.ord kJoint (sl ht))) ν).continuousAt.continuousWithinAt
  apply tendsto_nhds_unique_of_eventuallyEq (ct hz hw) (ct hw hz)
  filter_upwards [regular ν] with u hu
  have hm := crossI (-u) hz hw
  have he {s : ℂ} (hs : s ∈ H) : diff (-u) s = diff u s := by
    rw [diff, coshSolution_even, second_even u s (sl hs), diff]
  rw [he hz, he hw] at hm
  simp only [besselK, orderQuot, ite_eq_right hu, kNum]
  linear_combination ((π / 2 : ℂ) / orderSin u) * hm -
    ((π / 2 : ℂ) / orderSin u) * crossI u hz hw

lemma equality (ν z : ℂ) (hz : 0 < z.re) : besselK ν z = coshSolution ν z := by
  have hm := isOpen_slitPlane.mem_nhds (sl hz)
  have hi := ((Joint.arg iJoint ν).differentiableAt hm).hasDerivAt
  have hk := ((Joint.arg kJoint ν).differentiableAt hm).hasDerivAt
  have e : (fun w => diff ν z * (besselI ν z * besselK ν w - besselK ν z * besselI ν w))
      =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
    filter_upwards [op.eventually_mem (show z ∈ H from hz)] with w hw
    linear_combination besselI ν z * crossK ν hz hw - besselK ν z * crossI ν hz hw
  have d := (((hk.const_mul (besselI ν z)).fun_sub
    (hi.const_mul (besselK ν z))).const_mul (diff ν z)).congr_of_eventuallyEq e.symm
  have h := d.unique (hasDerivAt_const z (0 : ℂ))
  rw [mul_comm (besselK ν z)] at h
  have hW := W ν z hz
  unfold wronskian at hW
  apply Eq.symm
  apply sub_eq_zero.mp
  change diff ν z = 0
  linear_combination diff ν z * hW - z * h

end CoshIdentification

theorem besselK_cosh (ν z : ℂ) (hz : 0 < z.re) : besselK ν z = coshSolution ν z :=
  CoshIdentification.equality ν z hz

theorem besselK_pos (ν x : ℝ) (hx : 0 < x) : ∃ y : ℝ, 0 < y ∧ besselK ν x = (y : ℂ) := by
  let f := fun t : ℝ => Real.exp (-x * Real.cosh t) * Real.cosh (ν*t)
  have hp (t : ℝ) : 0 < f t := mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have e : coshKernel ν x = fun t => (f t : ℂ) := by
    funext t
    simp [coshKernel, f]
  have hi := coshKernel_integrable ν x (by simpa using hx)
  rw [e] at hi
  have hf : IntegrableOn f (Ioi 0) := by
    simpa [IntegrableOn] using hi.re
  refine ⟨∫ t in Ioi 0, f t, ?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun t => (hp t).le) hf]
    exact lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty))
      (measure_mono fun t ht => ⟨(hp t).ne', ht⟩)
  · rw [besselK_cosh _ _ (by simpa using hx), coshSolution, e, integral_complex_ofReal]

end JointExpansions.AN14
