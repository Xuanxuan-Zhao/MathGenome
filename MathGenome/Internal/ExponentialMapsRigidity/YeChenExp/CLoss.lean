import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLossDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.CLoss

open private density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private exponentialModel_hasStrictDerivAt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLossDef

private theorem H_zero : H 0 = 0 := by
  simp [H, Specs.YeChenExp.CLossDef.H, Specs.YeChenExp.CLossDef.B]

private theorem H_log {t : ℝ} (ht : t ≠ 0) : H t = Real.log (Real.sinh t / t) := by
  change -Real.log (if t = 0 then 1 else t / Real.sinh t) = _
  rw [ite_eq_right ht, ← Real.log_inv, inv_div]

theorem infiniteLoss_log : infiniteLoss_log_type :=
  fun _ ht => H_log ht.ne'

private theorem sinh_exp_difference (t : ℝ) :
    1 - Real.exp (-t) ^ 2 = 2 * Real.exp (-t) * Real.sinh t := by
  rw [Real.sinh_eq]
  have he : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -he

theorem exponentialModel_loss : exponentialModel_loss_type := by
  intro w hw
  change 0 < w.re at hw
  have hyn : ‖exponentialModel w‖ = Real.exp (-w.re) := by
    exact Complex.norm_exp _
  have hu : -Real.log ‖exponentialModel w‖ = w.re := by
    rw [hyn, Real.log_exp, neg_neg]
  have hder : ‖deriv exponentialModel w‖ = ‖exponentialModel w‖ := by
    rw [(exponentialModel_hasStrictDerivAt w).hasDerivAt.deriv, norm_neg]
  have hd : hyperbolicDeriv rightHalfPlane unitDisk exponentialModel w = B w.re := by
    have hr : hyperbolicDensity rightHalfPlane w = 1 / w.re := by
      change hyperbolicDensity {z : ℂ | 0 < z.re} w = _
      simpa using (hyperbolicDensity_halfPlane 0).2 w hw
    have hy := exponentialModel_on_rightHalfPlane.2 (show w ∈ rightHalfPlane from hw)
    change ‖deriv exponentialModel w‖ * hyperbolicDensity unitDisk (exponentialModel w) /
      hyperbolicDensity rightHalfPlane w = _
    rw [density_disk hy, hr, hder, hyn, sinh_exp_difference]
    change _ = if w.re = 0 then 1 else w.re / Real.sinh w.re
    rw [ite_eq_right hw.ne']
    field_simp [(Real.sinh_pos_iff.mpr hw).ne']
  dsimp only
  rw [hu]
  exact ⟨Complex.exp_ne_zero _, hw, rfl, hd, congrArg (fun r => -Real.log r) hd⟩

theorem powerModel_loss : powerModel_loss_type := by
  intro m hm x hx hy
  let s := -Real.log ‖x‖
  let u := -Real.log ‖powerModel m x‖
  have hm₀ : 0 < m := by omega
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm₀
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr (by
    intro e
    apply hy
    change x ^ m = 0
    simp [e, hm₀.ne'])
  have hx₁ : ‖x‖ < 1 := by
    change dist x 0 < 1 at hx
    simpa using hx
  have hs : 0 < s := neg_pos.mpr (Real.log_neg hx₀ hx₁)
  have hu : u = (m : ℝ) * s := by
    change -Real.log ‖x ^ m‖ = _
    rw [norm_pow, Real.log_pow]
    dsimp [s]
    ring
  have hu₀ : 0 < u := hu ▸ mul_pos hmR hs
  have hus : u / (m : ℝ) = s := by
    rw [hu]
    field_simp
  have hex : Real.exp (-s) = ‖x‖ := by
    dsimp [s]
    rw [neg_neg, Real.exp_log hx₀]
  have hey : Real.exp (-u) = ‖powerModel m x‖ := by
    dsimp [u]
    rw [neg_neg, Real.exp_log (norm_pos_iff.mpr hy)]
  have hpow : ‖x‖ ^ (m - 1) * ‖x‖ = ‖powerModel m x‖ := by
    change _ = ‖x ^ m‖
    rw [norm_pow, ← pow_succ, Nat.sub_add_cancel hm₀]
  have hdp : ‖deriv (powerModel m) x‖ = (m : ℝ) * ‖x‖ ^ (m - 1) := by
    change ‖deriv (fun z : ℂ => z ^ m) x‖ = _
    rw [(hasDerivAt_pow m x).deriv, norm_mul, Complex.norm_natCast, norm_pow]
  have hder : hyperbolicDeriv unitDisk unitDisk (powerModel m) x =
      (m : ℝ) * Real.sinh s / Real.sinh u := by
    change ‖deriv (powerModel m) x‖ * hyperbolicDensity unitDisk (powerModel m x) /
      hyperbolicDensity unitDisk x = _
    rw [hdp, density_disk ((powerModel_on_unitDisk m hm).2 hx), density_disk hx]
    conv_lhs =>
      rw [← hex, ← hey, sinh_exp_difference, sinh_exp_difference, hex, hey]
    have hs' := (Real.sinh_pos_iff.mpr hs).ne'
    have hu' := (Real.sinh_pos_iff.mpr hu₀).ne'
    field_simp [hx₀.ne', norm_ne_zero_iff.mpr hy, hs', hu']
    exact hpow
  refine ⟨hu₀, hu, ?_⟩
  change -Real.log (hyperbolicDeriv unitDisk unitDisk (powerModel m) x) =
    H u - H (u / (m : ℝ))
  rw [hder, hus, H_log hu₀.ne', H_log hs.ne', ← Real.log_inv,
      ← Real.log_div (div_ne_zero (Real.sinh_pos_iff.mpr hu₀).ne' hu₀.ne')
        (div_ne_zero (Real.sinh_pos_iff.mpr hs).ne' hs.ne')]
  congr 1
  rw [inv_div, hu]
  field_simp [(Real.sinh_pos_iff.mpr hs).ne']

private theorem mul_cosh_sub_sinh_pos {t : ℝ} (ht : 0 < t) :
    0 < t * Real.cosh t - Real.sinh t := by
  have hd (x : ℝ) : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y)
      (x * Real.sinh x) x := by
    convert (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)) using 1
    · rfl
    · simp
  have hmono : StrictMonoOn (fun y => y * Real.cosh y - Real.sinh y) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hd x).deriv]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  simpa using hmono (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) ht.le ht

theorem H_hasDerivAt_pos : H_hasDerivAt_pos_type := by
  intro t ht
  have hsh := Real.sinh_pos_iff.mpr ht
  refine ⟨?_, ?_⟩
  · have hd := ((Real.hasDerivAt_sinh t).log hsh.ne').sub
      ((hasDerivAt_id t).log ht.ne')
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht.ne'] with x hx
    change H x = Real.log (Real.sinh x) - Real.log x
    rw [H_log hx, Real.log_div (Real.sinh_ne_zero.mpr hx) hx]
  · rw [sub_pos, div_lt_div_iff₀ ht hsh]
    simpa [mul_comm] using sub_pos.mp (mul_cosh_sub_sinh_pos ht)

private theorem H_strictMono : StrictMonoOn H (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun t ht => (H_hasDerivAt_pos t ht).1.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(H_hasDerivAt_pos t ht).1.deriv]
    exact (H_hasDerivAt_pos t ht).2

private theorem H_pos {t : ℝ} (ht : 0 < t) : 0 < H t := by
  rw [H_log ht.ne', Real.log_pos_iff (div_pos (Real.sinh_pos_iff.mpr ht) ht).le,
    one_lt_div ht]
  exact Real.self_lt_sinh_iff.mpr ht

theorem finiteLoss_two : finiteLoss_two_type := by
  have h (u : ℝ) (hu : 0 < u) : finiteLoss 2 u = Real.log (Real.cosh (u / 2)) := by
    have hv : 0 < u / 2 := by positivity
    change H u - H (u / 2) = _
    rw [H_log hu.ne', H_log hv.ne', ← Real.log_div
      (div_ne_zero (Real.sinh_pos_iff.mpr hu).ne' hu.ne')
      (div_ne_zero (Real.sinh_pos_iff.mpr hv).ne' hv.ne')]
    nth_rw 1 [show u = 2 * (u / 2) by ring]
    rw [Real.sinh_two_mul]
    congr 1
    field_simp [(Real.sinh_pos_iff.mpr hv).ne']
  refine ⟨h, fun s hs => ?_⟩
  simpa using h (2 * s) (by positivity)

theorem finiteLoss_mono : finiteLoss_mono_type := by
  intro m n hm hmn u hu
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hn₀ := hm'.trans_le hn'
  change H u - H (u / (m : ℝ)) ≤ H u - H (u / (n : ℝ))
  exact sub_le_sub_left (H_strictMono.monotoneOn (div_pos hu hn₀) (div_pos hu hm')
    (div_le_div_of_nonneg_left hu.le hm' hn')) _

theorem finiteLoss_bounds : finiteLoss_bounds_type := by
  intro m hm u hu
  have hv : 0 < u / 2 := by positivity
  refine ⟨?_, finiteLoss_mono le_rfl hm u hu, ?_⟩
  · rw [finiteLoss_two.1 u hu]
    change H u / 2 ≤ _
    rw [H_log hu.ne']
    have hc := Real.cosh_pos (u / 2)
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
    apply Real.log_le_log (div_pos (Real.sinh_pos_iff.mpr hu) hu)
    nth_rw 1 [show u = 2 * (u / 2) by ring]
    rw [Real.sinh_two_mul, div_le_iff₀ hu]
    have h := sub_pos.mp (mul_cosh_sub_sinh_pos hv)
    nlinarith [mul_le_mul_of_nonneg_left h.le hc.le]
  · change H u - H (u / (m : ℝ)) ≤ H u
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    exact sub_le_self _ (H_pos (div_pos hu hm')).le

/-- Apply the exponential remainder bound at both signs. The even terms cancel
in the sine difference, and the odd terms cancel in the cosine sum. -/
private theorem hyperbolic_taylor {t : ℝ} (ht : |t| ≤ 1) :
    |Real.sinh t - (t + t ^ 3 / 6)| ≤ |t| ^ 5 ∧
    |Real.cosh t - (1 + t ^ 2 / 2)| ≤ |t| ^ 4 := by
  let p := fun x : ℝ => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24
  have he (x : ℝ) (hx : |x| ≤ 1) : |Real.exp x - p x| ≤ |x| ^ 5 / 100 := by
    have h := Real.exp_bound hx (n := 5) (by decide)
    norm_num [Finset.sum_range_succ, p, Nat.factorial] at h ⊢
    convert h using 2
    ring
  have h1 := he t ht
  have h2 := he (-t) (by rwa [abs_neg])
  rw [abs_neg] at h2
  constructor
  · have heq : Real.sinh t - (t + t ^ 3 / 6) =
        ((Real.exp t - p t) - (Real.exp (-t) - p (-t))) / 2 := by
      rw [Real.sinh_eq]
      dsimp [p]
      ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb := abs_sub_le (Real.exp t - p t) (0 : ℝ) (Real.exp (-t) - p (-t))
    simp only [sub_zero, zero_sub, abs_neg] at hb
    linarith [pow_nonneg (abs_nonneg t) 5]
  · have heq : Real.cosh t - (1 + t ^ 2 / 2) =
        ((Real.exp t - p t) + (Real.exp (-t) - p (-t))) / 2 + t ^ 4 / 24 := by
      rw [Real.cosh_eq]
      dsimp [p]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by positivity : 0 ≤ t ^ 4 / 24)]
    have hb := abs_add_le (Real.exp t - p t) (Real.exp (-t) - p (-t))
    have hp : |t| ^ 5 ≤ |t| ^ 4 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) ht
    have h4 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    linarith [pow_nonneg (abs_nonneg t) 4]

private theorem sinh_div_taylor {t : ℝ} (ht : |t| ≤ 1) (hn : t ≠ 0) :
    |Real.sinh t / t - (1 + t ^ 2 / 6)| ≤ t ^ 4 := by
  rw [show Real.sinh t / t - (1 + t ^ 2 / 6) =
      (Real.sinh t - (t + t ^ 3 / 6)) / t by field_simp,
    abs_div, div_le_iff₀ (abs_pos.mpr hn)]
  have heq : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  simpa only [show |t| ^ 5 = t ^ 4 * |t| by rw [pow_succ, heq]] using (hyperbolic_taylor ht).1

private theorem H_taylor_bound {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |H t - t ^ 2 / 6| ≤ 3 * t ^ 4 := by
  by_cases hn : t = 0
  · simp [hn, H_zero]
  have h := sinh_div_taylor (by linarith : |t| ≤ 1) hn
  -- The logarithm contributes a quadratic error in this increment.
  let p := Real.sinh t / t - 1
  have hp : |p - t ^ 2 / 6| ≤ t ^ 4 := by
    convert h using 1
    dsimp [p]
    ring
  have hsq : t ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht), sq_abs t]
  have h4 : t ^ 4 ≤ t ^ 2 * (1 / 4) := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hsq)]
  have hp' : |p| ≤ t ^ 2 := by
    have h' := abs_add_le (p - t ^ 2 / 6) (t ^ 2 / 6)
    rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 6)] at h'
    linarith [sq_nonneg t]
  have hp1 : |(-p)| < 1 := by rw [abs_neg]; linarith
  have hl := Real.abs_log_sub_add_sum_range_le hp1 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg] at hl
  have hl' : |Real.log (1 + p) - p| ≤ 2 * t ^ 4 := by
    have hl' : |Real.log (1 + p) - p| ≤ |p| ^ 2 / (1 - |p|) := by
      simpa only [sub_neg_eq_add, sub_eq_add_neg, add_comm, neg_neg, Nat.reduceAdd] using hl
    refine hl'.trans ?_
    apply (div_le_iff₀ (by linarith : 0 < 1 - |p|)).mpr
    calc
      |p| ^ 2 ≤ (t ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp' _
      _ ≤ 2 * t ^ 4 * (1 - |p|) := by
        have hb : 0 ≤ 2 * (1 - |p|) - 1 := by linarith
        nlinarith [mul_nonneg (pow_nonneg (abs_nonneg t) 4) hb,
          show |t| ^ 4 = t ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
  rw [H_log hn, show Real.sinh t / t = 1 + p by dsimp [p]; ring,
    show Real.log (1 + p) - t ^ 2 / 6 =
      (Real.log (1 + p) - p) + (p - t ^ 2 / 6) by ring]
  linarith [abs_add_le (Real.log (1 + p) - p) (p - t ^ 2 / 6)]

theorem loss_taylor_uniform : loss_taylor_uniform_type := by
  refine ⟨6, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro t ht
  have h := H_taylor_bound ht
  refine ⟨?_, ?_⟩
  · change |H t - t ^ 2 / 6| ≤ _
    linarith [show 0 ≤ t ^ 4 by positivity]
  intro m hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  -- The same neighborhood and remainder estimate apply at the scaled height.
  have hscale : |t / (m : ℝ)| ≤ |t| := by
    rw [abs_div, abs_of_nonneg (by linarith : (0 : ℝ) ≤ m)]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hh := H_taylor_bound (hscale.trans ht)
  have hp : (t / (m : ℝ)) ^ 4 ≤ t ^ 4 := by
    have hp' := pow_le_pow_left₀ (abs_nonneg _) hscale 4
    rwa [← abs_pow, ← abs_pow, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at hp'
  change |H t - H (t / (m : ℝ)) - (1 - ((m : ℝ)⁻¹) ^ 2) * t ^ 2 / 6| ≤ _
  rw [show H t - H (t / (m : ℝ)) - (1 - ((m : ℝ)⁻¹) ^ 2) * t ^ 2 / 6 =
      (H t - t ^ 2 / 6) - (H (t / (m : ℝ)) - (t / (m : ℝ)) ^ 2 / 6) by
      simp only [div_eq_mul_inv]; ring]
  have hb := abs_sub_le (H t - t ^ 2 / 6) (0 : ℝ)
    (H (t / (m : ℝ)) - (t / (m : ℝ)) ^ 2 / 6)
  simp only [sub_zero, zero_sub, abs_neg] at hb
  linarith

private theorem tendsto_div_sq_of_taylor {f : ℝ → ℝ} {a C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo 0 δ, |f t - a * t ^ 2| ≤ C * t ^ 4) :
    Tendsto (fun t => f t / t ^ 2) (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (g := fun t => C * t ^ 2)
    (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with t ht htd
    have hp : 0 < t ^ 2 := pow_pos ht _
    rw [Real.dist_eq, show f t / t ^ 2 - a = (f t - a * t ^ 2) / t ^ 2 by
      rw [sub_div, mul_div_cancel_right₀ _ hp.ne']]
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact (h t ⟨ht, htd⟩).trans_eq (by ring)
  · have hz : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ 2)) :=
      (continuous_const.mul (continuous_id.pow 2)).continuousAt
    simpa using hz.mono_left nhdsWithin_le_nhds

private theorem X_hasDerivAt (t : ℝ) : HasDerivAt X (Real.sinh t / 2) t := by
  have h := (((hasDerivAt_id t).div_const 2).sinh).pow 2
  change HasDerivAt (fun t : ℝ => Real.sinh (t / 2) ^ 2) _ t
  convert h using 1 <;> try rfl
  rw [show Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) by
    conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.sinh_two_mul]]
  simp
  ring

private theorem H_deriv_X_formula {t : ℝ} (ht : 0 < t) :
    deriv H t / deriv X t =
      (Real.cosh t / Real.sinh t - 1 / t) / (Real.sinh t / 2) := by
  rw [(H_hasDerivAt_pos t ht).1.deriv, (X_hasDerivAt t).deriv]

theorem H_deriv_X_limit : H_deriv_X_limit_type := by
  -- Cancel the quadratic zero in the numerator against the squared sinh.
  have ha : Tendsto (fun t : ℝ => (Real.cosh t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    apply tendsto_div_sq_of_taylor (C := 1) (δ := 1) (by norm_num)
    intro t ht
    have habs : |t| = t := abs_of_pos ht.1
    simpa only [habs, one_mul, show Real.cosh t - 1 - 1 / 2 * t ^ 2 =
      Real.cosh t - (1 + t ^ 2 / 2) by ring] using
        (hyperbolic_taylor (show |t| ≤ 1 by rw [habs]; exact ht.2.le)).2
  have hb : Tendsto (fun t : ℝ => (Real.sinh t / t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    apply tendsto_div_sq_of_taylor (C := 1) (δ := 1) (by norm_num)
    intro t ht
    simpa only [one_mul, show Real.sinh t / t - 1 - 1 / 6 * t ^ 2 =
      Real.sinh t / t - (1 + t ^ 2 / 6) by ring] using
        sinh_div_taylor (show |t| ≤ 1 by rw [abs_of_pos ht.1]; exact ht.2.le) (ne_of_gt ht.1)
  have ht₂ : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.pow 2
  have hc : Tendsto (fun t : ℝ => Real.sinh t / t) (𝓝[>] 0) (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add (ht₂.mul hb)
    simp only [zero_mul, add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    field_simp [ne_of_gt (mem_Ioi.mp ht)]
    ring
  have hlim := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((ha.sub hb).div (hc.pow 2) (by norm_num))
  norm_num at hlim
  apply hlim.congr'
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  change 2 * (((Real.cosh t - 1) / t ^ 2 - (Real.sinh t / t - 1) / t ^ 2) /
      (Real.sinh t / t) ^ 2) = deriv H t / deriv X t
  rw [H_deriv_X_formula ht]
  field_simp [ne_of_gt (mem_Ioi.mp ht), (Real.sinh_pos_iff.mpr ht).ne']
  ring

private theorem continuousOn_fill_right {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (h₀ : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    ContinuousOn (fun t => if t = 0 then a else f t) (Ici 0) := by
  intro t ht
  by_cases hz : t = 0
  · subst t
    rw [← Set.Ioi_insert, continuousWithinAt_insert_self]
    change Tendsto (fun t => if t = 0 then a else f t) (𝓝[>] 0)
      (𝓝 (if (0 : ℝ) = 0 then a else f 0))
    rw [ite_eq_left rfl]
    apply h₀.congr'
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    exact (ite_eq_right (ne_of_gt (mem_Ioi.mp ht))).symm
  · have ht' : t ∈ Ioi (0 : ℝ) := lt_of_le_of_ne ht (Ne.symm hz)
    apply ContinuousAt.continuousWithinAt
    apply ((hf t ht').continuousAt (Ioi_mem_nhds ht')).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht'] with u hu
    exact ite_eq_right (ne_of_gt (mem_Ioi.mp hu))

theorem H_deriv_X_pos_on : H_deriv_X_pos_on_type := by
  intro M hM
  let f := fun t : ℝ => if t = 0 then 2 / 3 else deriv H t / deriv X t
  have hc : ContinuousOn f (Icc 0 M) := by
    apply (continuousOn_fill_right ?_ H_deriv_X_limit).mono Icc_subset_Ici_self
    apply ContinuousOn.congr _ (fun t ht => H_deriv_X_formula ht)
    intro t ht
    have hs := Real.sinh_pos_iff.mpr ht
    exact (((Real.continuous_cosh.continuousAt.div Real.continuous_sinh.continuousAt hs.ne').sub
      (continuousAt_const.div continuousAt_id (ne_of_gt ht))).div
      (Real.continuous_sinh.continuousAt.div_const 2) (by positivity)).continuousWithinAt
  have hp (t : ℝ) (ht : t ∈ Icc 0 M) : 0 < f t := by
    by_cases hz : t = 0
    · simp [hz, f]
    · have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      change 0 < (if t = 0 then 2 / 3 else deriv H t / deriv X t)
      rw [ite_eq_right hz, H_deriv_X_formula ht']
      exact div_pos (H_hasDerivAt_pos t ht').2 (half_pos (Real.sinh_pos_iff.mpr ht'))
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hM⟩ hc
  exact ⟨f t, hp t ht, fun u hu => hmin hu⟩

theorem H_quadratic_on : H_quadratic_on_type := by
  intro M hM
  let f := fun t : ℝ => if t = 0 then 1 / 6 else H t / t ^ 2
  have hlim : Tendsto (fun t : ℝ => H t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    apply tendsto_div_sq_of_taylor (C := 3) (δ := 1 / 2) (by norm_num)
    intro t ht
    simpa only [show 1 / 6 * t ^ 2 = t ^ 2 / 6 by ring] using
      H_taylor_bound (show |t| ≤ 1 / 2 by rw [abs_of_pos ht.1]; exact ht.2.le)
  have hc : ContinuousOn f (Icc 0 M) := by
    apply (continuousOn_fill_right ?_ hlim).mono Icc_subset_Ici_self
    intro t ht
    exact ((H_hasDerivAt_pos t ht).1.continuousAt.div
      (continuous_id.pow 2).continuousAt (pow_ne_zero _ (ne_of_gt ht))).continuousWithinAt
  have hp (t : ℝ) (ht : t ∈ Icc 0 M) : 0 < f t := by
    by_cases hz : t = 0
    · simp [hz, f]
    · have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
      change 0 < (if t = 0 then 1 / 6 else H t / t ^ 2)
      rw [ite_eq_right hz]
      exact div_pos (H_pos ht') (pow_pos ht' _)
  have hI : (Icc (0 : ℝ) M).Nonempty := ⟨0, le_rfl, hM⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hI hc
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hI hc
  refine ⟨f a, f b, hp a ha, hp b hb, fun t ht => ?_⟩
  by_cases hz : t = 0
  · simp [hz, H_zero]
  · have ht' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hlo : f a ≤ H t / t ^ 2 := by simpa [f, hz] using hmin ht
    have hhi : H t / t ^ 2 ≤ f b := by simpa [f, hz] using hmax ht
    exact ⟨(le_div_iff₀ (pow_pos ht' _)).mp hlo, (div_le_iff₀ (pow_pos ht' _)).mp hhi⟩

end YeChenExp
