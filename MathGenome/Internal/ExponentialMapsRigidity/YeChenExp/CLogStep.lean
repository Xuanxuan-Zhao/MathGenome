import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDepthDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLogStep
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Filter Set
open scoped ENNReal Topology YeChenExp

namespace YeChenExp

open Specs.YeChenExp.CLogStep

private theorem isOpen_depthHalfPlane : IsOpen depthHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private def logCoordinate (φ : ℂ → ℂ) (z V : ℂ) : ℂ :=
  Complex.exp ((depthAngle φ z : ℂ) * Complex.I - (depthDelta φ z : ℂ) * V)

private theorem logCoordinate_norm (φ : ℂ → ℂ) (z V : ℂ) :
    ‖logCoordinate φ z V‖ = Real.exp (-(depthDelta φ z * V.re)) := by
  rw [logCoordinate, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.sub_re]

private theorem logCoordinate_mem {φ : ℂ → ℂ} {z V : ℂ}
    (hδ : 0 < depthDelta φ z) (hV : V ∈ depthHalfPlane) :
    logCoordinate φ z V ∈ 𝔻 := by
  rw [show (𝔻 : Set ℂ) = Metric.ball 0 1 from rfl, mem_ball_zero_iff,
    logCoordinate_norm, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (mul_pos hδ hV)

private theorem eventual_radius {l : Filter ℕ} {D : ℕ → Set ℂ}
    {φ inv : ℕ → ℂ → ℂ} {H : ℕ → ℝ} {z : ℕ → ℂ}
    (hD : DepthDiskFamily l D φ inv H) (hz : ∀ᶠ n in l, z n ∈ D n)
    (hρ : Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1)) :
    ∀ᶠ n in l, 0 < depthRadius (φ n) (z n) ∧ depthRadius (φ n) (z n) < 1 := by
  filter_upwards [hz, hρ.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hp
  exact ⟨hp, mem_ball_zero_iff.mp ((hD.1 n).2.2.1 hn)⟩

private theorem delta_tendsto {l : Filter ℕ} {φ : ℕ → ℂ → ℂ} {z : ℕ → ℂ}
    (hρ : Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1)) :
    Tendsto (fun n => depthDelta (φ n) (z n)) l (𝓝 0) := by
  simpa [depthDelta, Specs.YeChenExp.CDepthDef.depthDelta] using
    ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hρ).neg

private theorem chart_depth {D : Set ℂ} {φ inv : ℂ → ℂ} {H : ℝ} {z V : ℂ}
    (hD : D12Complex.BiholomorphicPair D 𝔻 φ inv)
    (hδ : 0 < depthDelta φ z) (hV : V ∈ depthHalfPlane) :
    depth D φ H (depthLogChart φ inv z V) =
      ENNReal.ofReal (H / (2 * Real.pi) * depthDelta φ z * V.re) := by
  have he := logCoordinate_mem hδ hV
  change depth D φ H (inv (logCoordinate φ z V)) = _
  have hφ := hD.2.2.2.2.2 he
  classical
  simp only [depth, Specs.YeChenExp.CDepthDef.depth]
  rw [ite_eq_left (hD.2.2.2.1 he), hφ, ite_eq_right (show logCoordinate φ z V ≠ 0 from Complex.exp_ne_zero _),
    logCoordinate_norm, Real.log_exp]
  congr 1
  ring

private theorem normalized_formula {D : Set ℂ} {φ inv : ℂ → ℂ} {z V : ℂ}
    (hD : D12Complex.BiholomorphicPair D 𝔻 φ inv) (hz : z ∈ D)
    (hρ : 0 < depthRadius φ z) (hρ₁ : depthRadius φ z < 1) (hV : V ∈ depthHalfPlane) :
    logarithmicCayley φ z V ∈ 𝔻 ∧
      depthNormalizedChart φ inv z (logarithmicCayley φ z V) = depthLogChart φ inv z V := by
  let r : ℂ := (depthRadius φ z : ℂ)
  let e := Complex.exp (-(depthDelta φ z : ℂ) * V)
  let c := Complex.exp ((depthAngle φ z : ℂ) * Complex.I)
  have hδ : 0 < depthDelta φ z := neg_pos.mpr (Real.log_neg hρ hρ₁)
  have he := logCoordinate_mem hδ hV
  have hce : logCoordinate φ z V = c * e := by
    simp [logCoordinate, c, e, sub_eq_add_neg, Complex.exp_add, neg_mul]
  have hc : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he₁ : ‖e‖ < 1 := by
    have := mem_ball_zero_iff.mp he
    simpa [hce, norm_mul, hc] using this
  have hr : ‖r‖ < 1 := by simpa [r, abs_of_pos hρ] using hρ₁
  have hden {w : ℂ} (hw : ‖w‖ < 1) : 1 - r * w ≠ 0 := by
    intro h
    have hh : r * w = 1 := (sub_eq_zero.mp h).symm
    have hn : ‖r‖ * ‖w‖ < 1 := by nlinarith [norm_nonneg r, norm_nonneg w]
    rw [← norm_mul, hh, norm_one] at hn
    exact (lt_irrefl _ hn)
  obtain ⟨⟨g, hg⟩, -, hψ⟩ := depth_normalizedChart_spec hD hz
  let u := g (depthLogChart φ inv z V)
  have hΛ : depthLogChart φ inv z V ∈ D := hD.2.2.2.1 he
  have hu : u ∈ 𝔻 := hg.2.2.2.1 hΛ
  have huEq : depthNormalizedChart φ inv z u = depthLogChart φ inv z V :=
    hg.2.2.2.2.2 hΛ
  have hfrac := hψ u hu
  change φ (depthNormalizedChart φ inv z u) = _ at hfrac
  rw [huEq] at hfrac
  change φ (inv (logCoordinate φ z V)) = c * ((r - u) / (1 - r * u)) at hfrac
  rw [hD.2.2.2.2.2 he, hce, mul_right_inj' (Complex.exp_ne_zero _)] at hfrac
  have hcross := (eq_div_iff (hden (mem_ball_zero_iff.mp hu))).mp hfrac
  have hu' : u = logarithmicCayley φ z V := by
    change u = (r - e) / (1 - r * e)
    apply (eq_div_iff (hden he₁)).mpr
    linear_combination hcross
  exact ⟨hu' ▸ hu, hu' ▸ huEq⟩

private theorem cayley_tendsto {l : Filter ℕ} {φ : ℕ → ℂ → ℂ} {z : ℕ → ℂ}
    {K : Set ℂ} (hK : IsCompact K) (hKP : K ⊆ depthHalfPlane)
    (hρ : ∀ᶠ n in l, 0 < depthRadius (φ n) (z n))
    (hδpos : ∀ᶠ n in l, 0 < depthDelta (φ n) (z n))
    (hδ : Tendsto (fun n => depthDelta (φ n) (z n)) l (𝓝 0)) :
    TendstoUniformlyOn (fun n => logarithmicCayley (φ n) (z n)) depthCayley l K := by
  classical
  let S := dslope Complex.exp 0
  have hS : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      exact continuousAt_dslope_same.mpr Complex.differentiable_exp.differentiableAt
    · exact (continuousAt_dslope_of_ne hx).mpr Complex.continuous_exp.continuousAt
  have hS₀ : S 0 = 1 := by simp [S, Complex.deriv_exp]
  have hmul (w : ℂ) : w * S w = Complex.exp w - 1 := by
    simpa [S, smul_eq_mul] using (sub_smul_dslope Complex.exp (0 : ℂ) w)
  let T (d : ℝ) (V : K) : ℂ :=
    ((V : ℂ) * S (-(d : ℂ) * V) - S (-(d : ℂ))) /
      ((1 + (V : ℂ)) * S (-(d : ℂ) * (1 + (V : ℂ))))
  have hden (d : ℝ) (V : K) : (1 + (V : ℂ)) * S (-(d : ℂ) * (1 + (V : ℂ))) ≠ 0 := by
    have hpos : 0 < (V : ℂ).re := hKP V.property
    have hre : 0 < (1 + (V : ℂ)).re := by simp [Complex.add_re]; linarith
    have hV : (1 + (V : ℂ)) ≠ 0 := by
      intro h
      rw [h, Complex.zero_re] at hre
      exact (lt_irrefl _ hre)
    apply mul_ne_zero hV
    by_cases hd : d = 0
    · simp [hd, hS₀]
    · intro h
      have hh := hmul (-(d : ℂ) * (1 + (V : ℂ)))
      rw [h, mul_zero, eq_comm, sub_eq_zero] at hh
      have hh' := congrArg norm hh
      rw [Complex.norm_exp, norm_one, ← Real.exp_zero, Real.exp_eq_exp] at hh'
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, neg_zero, zero_mul, sub_zero] at hh'
      exact hd (neg_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right hre.ne'))
  have hc : Continuous (Function.uncurry T) := by
    dsimp [Function.uncurry, T]
    have hd : Continuous (fun x : ℝ × K => (x.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
    have hv : Continuous (fun x : ℝ × K => (x.2 : ℂ)) := continuous_subtype_val.comp continuous_snd
    exact ((hv.mul (hS.comp (hd.neg.mul hv))).sub (hS.comp hd.neg)).div
      ((continuous_const.add hv).mul (hS.comp (hd.neg.mul (continuous_const.add hv))))
      (fun x => hden x.1 x.2)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have ht : TendstoUniformlyOn (fun n V => if h : V ∈ K then
      T (depthDelta (φ n) (z n)) ⟨V, h⟩ else 0)
      (fun V => if h : V ∈ K then T 0 ⟨V, h⟩ else 0) l K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have he := (Metric.tendstoUniformly_iff.mp (hc.tendstoUniformly T 0)) ε hε
    filter_upwards [hδ.eventually he] with n hn V hV
    simpa only [dite_eq_left hV] using hn ⟨V, hV⟩
  refine (ht.congr ?_).congr_right ?_
  · filter_upwards [hρ, hδpos] with n hn hd V hV
    simp only [dite_eq_left hV]
    let V : K := ⟨V, hV⟩
    let d := depthDelta (φ n) (z n)
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have hr : Complex.exp (-(d : ℂ)) = (depthRadius (φ n) (z n) : ℂ) := by
      simpa [d, depthDelta, Specs.YeChenExp.CDepthDef.depthDelta, ← Complex.ofReal_exp]
        using congrArg Complex.ofReal (Real.exp_log hn)
    have hnum : (d : ℂ) * ((V : ℂ) * S (-(d : ℂ) * V) - S (-(d : ℂ))) =
        (depthRadius (φ n) (z n) : ℂ) - Complex.exp (-(d : ℂ) * V) := by
      calc
        _ = - (-(d : ℂ) * ((V : ℂ) * S (-(d : ℂ) * V) - S (-(d : ℂ)))) := by ring
        _ = _ := by rw [mul_sub, ← mul_assoc, hmul, hmul, hr]; ring
    have hden' : (d : ℂ) * ((1 + (V : ℂ)) * S (-(d : ℂ) * (1 + (V : ℂ)))) =
        1 - (depthRadius (φ n) (z n) : ℂ) * Complex.exp (-(d : ℂ) * V) := by
      calc
        _ = - (-(d : ℂ) * ((1 + (V : ℂ)) * S (-(d : ℂ) * (1 + (V : ℂ))))) := by ring
        _ = _ := by rw [← mul_assoc, hmul, mul_add, mul_one, Complex.exp_add, hr]; ring
    change T d V = logarithmicCayley (φ n) (z n) V
    simp only [T, logarithmicCayley]
    change _ = (_ - Complex.exp (-(d : ℂ) * V)) / (_ - _ * Complex.exp (-(d : ℂ) * V))
    rw [← hnum, ← hden', mul_div_mul_left _ _ hd']
  · intro V hV
    simp [hV, T, hS₀, depthCayley, Specs.YeChenExp.CDepthDef.depthCayley, add_comm]

theorem logarithmic_normalization : logarithmic_normalization_type := by
  intro l D φ inv H z hD hz hρ
  have hr := eventual_radius hD hz hρ
  have hd : ∀ᶠ n in l, 0 < depthDelta (φ n) (z n) :=
    hr.mono fun _ hh => neg_pos.mpr (Real.log_neg hh.1 hh.2)
  have hdlim := delta_tendsto hρ
  refine ⟨?_, ?_⟩
  · filter_upwards [hz, hr, hd] with n hn hrad hδ
    have hmark : markedDepth D φ H z n = ENNReal.ofReal (depthScale φ H z n) := by
      classical
      have hne : φ n (z n) ≠ 0 := norm_ne_zero_iff.mp hrad.1.ne'
      simp only [markedDepth, Specs.YeChenExp.CDepthDef.markedDepth,
        Specs.YeChenExp.CDepthDef.depth, ite_eq_left hn, ite_eq_right hne, depthScale,
        Specs.YeChenExp.CDepthDef.depthDelta, Specs.YeChenExp.CDepthDef.depthRadius,
        mul_neg, neg_mul]
    refine ⟨hrad.1, hmark, fun V hV => ?_⟩
    obtain ⟨hmem, heq⟩ := normalized_formula (hD.1 n) hn hrad.1 hrad.2 hV
    exact ⟨hmem, heq, chart_depth (hD.1 n) hδ hV⟩
  · intro K hK hKP
    refine ⟨cayley_tendsto hK hKP (hr.mono fun _ h => h.1) hd hdlim, ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hev := (hdlim.mul_const (max R 1)).eventually
      (Iio_mem_nhds (show 0 * max R 1 < Real.pi by simpa using Real.pi_pos))
    filter_upwards [hd, hev] with n hδ hb
    refine ⟨?_, ⟨isOpen_depthHalfPlane, ?_⟩⟩
    swap
    · intro V hV
      have hmem := logCoordinate_mem hδ hV
      exact ((hD.1 n).2.1.2 _ hmem).comp V (by unfold logCoordinate; fun_prop)
    intro V hV W hW hVW
    have heV := logCoordinate_mem hδ (hKP hV)
    have heW := logCoordinate_mem hδ (hKP hW)
    change inv n (logCoordinate (φ n) (z n) V) = inv n (logCoordinate (φ n) (z n) W) at hVW
    have he := ((hD.1 n).2.2.2.2.2.injOn heV heW hVW)
    simp only [logCoordinate, sub_eq_add_neg, Complex.exp_add] at he
    have hex := (mul_right_inj' (Complex.exp_ne_zero _)).mp he
    have him (X : ℂ) (hX : X ∈ K) :
        |(-(↑(depthDelta (φ n) (z n)) * X)).im| < Real.pi := by
      have hnorm := (Complex.abs_im_le_norm X).trans ((hR X hX).trans (le_max_left R 1))
      simp only [Complex.neg_im, abs_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, abs_mul, abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left hnorm hδ.le).trans_lt hb
    have hi X hX := abs_lt.mp (him X hX)
    have hh := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (hi V hV).1 (hi V hV).2.le (hi W hW).1 (hi W hW).2.le hex
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne')) (neg_injective hh)


private theorem eventual_cutoff {l : Filter ℕ} {κ : ℝ≥0∞} {k : ℕ → ℝ}
    (hk : Tendsto (fun n => ENNReal.ofReal (k n)) l (𝓝 κ))
    {b c : ℝ} (hc : 0 < c) (hb : ENNReal.ofReal (b / c) < κ) :
    ∀ᶠ n in l, b ≤ k n * c := by
  filter_upwards [hk.eventually (Ioi_mem_nhds hb)] with n hn
  exact (div_le_iff₀ hc).mp (le_of_lt (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1)

private theorem rotation_phase (H δ : ℝ) (σ : ℤ) (β : ℝ) (hH : H ≠ 0) (hδ : δ ≠ 0) :
    (δ : ℂ) * (Complex.I * (((σ : ℝ) * β / (H / (2 * Real.pi) * δ) : ℝ) : ℂ)) =
      (((2 * Real.pi) * (σ : ℝ) * β / H : ℝ) : ℂ) * Complex.I := by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hH, Complex.ofReal_ne_zero.mpr hδ,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem logarithmic_return : logarithmic_return_type := by
  intro l D φ inv H z f σ u β κ hD hz hρ hκ hκlim hf hrot
  let Λ n := depthLogChart (φ n) (inv n) (z n)
  let E n := logCoordinate (φ n) (z n)
  let k := depthScale φ H z
  let δ n := depthDelta (φ n) (z n)
  let s n : ℂ := Complex.I * ((σ : ℝ) * β n / k n : ℝ)
  let W n V := E n (V + s n)
  let F n V := φ n ((f^[u n]) (Λ n V))
  let L n V := V + s n - Complex.log (F n V / W n V) / (δ n : ℂ)
  have normData := (logarithmic_normalization hD hz hρ).1
  have hk : Tendsto (fun n => ENNReal.ofReal (k n)) l (𝓝 κ) :=
    hκlim.congr' (normData.mono fun _ h => h.2.1)
  have hδ : ∀ᶠ n in l, 0 < δ n := (eventual_radius hD hz hρ).mono
    fun _ h => neg_pos.mpr (Real.log_neg h.1 h.2)
  have hδlim : Tendsto δ l (𝓝 0) := delta_tendsto hρ
  have skRe n : (s n).re = 0 := by simp [s, Complex.mul_re]
  have hWnorm n V : ‖W n V‖ = Real.exp (-(δ n * V.re)) := by
    change ‖E n (V + s n)‖ = _
    rw [logCoordinate_norm, Complex.add_re, skRe, add_zero]
  have control {K : Set ℂ} (hK : IsCompact K) (hKP : K ⊆ depthHalfPlane)
      (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in l, 0 < δ n ∧ 1 ≤ H n ∧ ∀ V ∈ K,
        (f^[u n]) (Λ n V) ∈ D n ∧ H n * ‖F n V / W n V - 1‖ ≤ 2 * η := by
    by_cases hne : K.Nonempty
    swap
    · filter_upwards [hδ, hD.2.2.eventually_ge_atTop 1] with n hd hH
      exact ⟨hd, hH, fun V hV => (hne ⟨V, hV⟩).elim⟩
    obtain ⟨V₀, hV₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
    let c := V₀.re
    have hc : 0 < c := hKP hV₀
    obtain ⟨b, hb, hcut, hrotb⟩ :
        ∃ b > 0, ENNReal.ofReal (b / c) < κ ∧ DepthRotationAt l D φ H f σ u β b := by
      by_cases ht : κ = ∞
      · rw [LogRotation, ite_eq_left ht] at hrot
        obtain ⟨b, hb, h⟩ := hrot
        exact ⟨b, hb, ht ▸ ENNReal.ofReal_lt_top, h⟩
      · have htpos : 0 < κ.toReal := ENNReal.toReal_pos hκ.ne' ht
        let b := κ.toReal / 2 * c
        have hb : 0 < b := mul_pos (half_pos htpos) hc
        rw [LogRotation, ite_eq_right ht] at hrot
        refine ⟨b, hb, ?_, hrot b hb⟩
        rw [← ENNReal.ofReal_toReal ht, show b / c = κ.toReal / 2 by
          dsimp [b]; field_simp]
        exact (ENNReal.ofReal_lt_ofReal_iff htpos).mpr (half_lt_self htpos)
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    have hsmall : ∀ᶠ n in l, δ n * R < Real.log 2 := by
      exact (hδlim.mul_const R).eventually
        (Iio_mem_nhds (by simpa using Real.log_pos (show (1 : ℝ) < 2 by norm_num)))
    filter_upwards [normData, hδ, hD.2.2.eventually_ge_atTop 1, eventual_cutoff hk hc hcut,
      hrotb.1, hrotb.2 η hη, hsmall] with n hdata hd hH hkc him herr hs
    refine ⟨hd, hH, fun V hV => ?_⟩
    have hVP := hKP hV
    have hkn : 0 < k n := mul_pos (div_pos (hD.2.1 n) (by positivity)) hd
    have hvdepth : ENNReal.ofReal b ≤ depth (D n) (φ n) (H n) (Λ n V) := by
      rw [show depth (D n) (φ n) (H n) (Λ n V) = _ from (hdata.2.2 V hVP).2.2]
      exact ENNReal.ofReal_le_ofReal (hkc.trans (mul_le_mul_of_nonneg_left (hmin hV) hkn.le))
    have he := logCoordinate_mem hd hVP
    have hφ : φ n (Λ n V) = E n V := (hD.1 n).2.2.2.2.2 he
    have hW : W n V = Complex.exp
        (((-(2 * Real.pi) * (σ : ℝ) * β n / H n : ℝ) : ℂ) * Complex.I) * E n V := by
      change Complex.exp (_ - (δ n : ℂ) * (V + s n)) = Complex.exp _ * Complex.exp _
      rw [← Complex.exp_add, mul_add, ← sub_sub, show (δ n : ℂ) * s n =
        (((2 * Real.pi) * (σ : ℝ) * β n / H n : ℝ) : ℂ) * Complex.I from
          rotation_phase _ _ _ _ (hD.2.1 n).ne' hd.ne']
      congr 1
      push_cast
      ring
    have heps := herr (Λ n V) hvdepth
    rw [hφ, ← hW] at heps
    change H n * ‖F n V - W n V‖ ≤ η at heps
    have hW₀ : (1 / 2 : ℝ) ≤ ‖W n V‖ := by
      rw [hWnorm, show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      apply Real.exp_le_exp.mpr
      have hVR := (Complex.re_le_norm V).trans (hR V hV)
      linarith [mul_le_mul_of_nonneg_left hVR hd.le]
    have hWne : W n V ≠ 0 := Complex.exp_ne_zero _
    refine ⟨him (Λ n V) hvdepth, ?_⟩
    rw [div_sub_one hWne, norm_div, ← mul_div_assoc]
    exact (div_le_iff₀ (by linarith : 0 < ‖W n V‖)).mpr (by nlinarith)
  refine ⟨L, ?_, ?_⟩
  · intro K hK hKP
    filter_upwards [control hK hKP (1 / 4) (by norm_num)] with n hn V hV
    obtain ⟨hd, hH, hh⟩ := hn
    obtain ⟨himage, herr⟩ := hh V hV
    have hsmall : ‖F n V / W n V - 1‖ ≤ 1 / 2 := by
      nlinarith [norm_nonneg (F n V / W n V - 1)]
    have hslit : F n V / W n V ∈ Complex.slitPlane := by
      simpa using Complex.mem_slitPlane_of_norm_lt_one (hsmall.trans_lt (by norm_num))
    have hFne : F n V / W n V ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hWne : W n V ≠ 0 := Complex.exp_ne_zero _
    have hcoord : E n (L n V) = F n V := by
      change Complex.exp (_ - (δ n : ℂ) *
          (V + s n - Complex.log (F n V / W n V) / (δ n : ℂ))) = _
      rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne'),
        show ∀ a b c : ℂ, a - (b - c) = a - b + c from fun a b c => by abel,
        Complex.exp_add, Complex.exp_log hFne]
      change W n V * (F n V / W n V) = F n V
      field_simp
    have hFdisk : F n V ∈ 𝔻 := (hD.1 n).2.2.1 himage
    have hLP : L n V ∈ depthHalfPlane := by
      have ht := mem_ball_zero_iff.mp hFdisk
      rw [← hcoord, show ‖E n (L n V)‖ = _ from logCoordinate_norm _ _ _,
        Real.exp_lt_one_iff, neg_lt_zero] at ht
      exact pos_of_mul_pos_right ht hd.le
    have hΛdiff : DifferentiableAt ℂ (Λ n) V := by
      have he := logCoordinate_mem hd (hKP hV)
      exact ((hD.1 n).2.1.2 _ he).comp V (by unfold logCoordinate; fun_prop)
    have hFdiff : DifferentiableAt ℂ (F n) V :=
      ((hD.1 n).1.2 _ himage).comp V (((hf.iterate (u n)) _).comp V hΛdiff)
    have hWdiff : DifferentiableAt ℂ (W n) V := by unfold W E logCoordinate; fun_prop
    have hLdiff : DifferentiableAt ℂ (L n) V :=
      (differentiableAt_id.add_const _).sub (((hFdiff.div hWdiff hWne).clog hslit).div_const _)
    refine ⟨hLP, hLdiff, ?_⟩
    change _ = inv n (E n (L n V))
    rw [hcoord]
    exact ((hD.1 n).2.2.2.2.1 himage).symm
  · intro K hK hKP ε hε
    let η := min (1 / 4) (ε * (2 * Real.pi) / 3)
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    filter_upwards [control hK hKP η hη] with n hn V hV
    obtain ⟨hd, hH, hh⟩ := hn
    have herr := (hh V hV).2
    have hη₁ : η ≤ 1 / 4 := min_le_left _ _
    have hη₂ : η ≤ ε * (2 * Real.pi) / 3 := min_le_right _ _
    have hs : ‖F n V / W n V - 1‖ ≤ 1 / 2 := by
      nlinarith [norm_nonneg (F n V / W n V - 1)]
    have hlog : ‖Complex.log (F n V / W n V)‖ ≤ (3 / 2) * ‖F n V / W n V - 1‖ := by
      simpa only [add_sub_cancel] using Complex.norm_log_one_add_half_le_self hs
    change k n * ‖L n V - (V + s n)‖ ≤ ε
    have heq : L n V - (V + s n) = -(Complex.log (F n V / W n V) / (δ n : ℂ)) := by
      dsimp [L]
      abel
    rw [heq, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    change H n / (2 * Real.pi) * δ n *
      (‖Complex.log (F n V / W n V)‖ / δ n) ≤ ε
    rw [mul_assoc, mul_div_cancel₀ _ hd.ne', div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have hlog' := mul_le_mul_of_nonneg_left hlog (hD.2.1 n).le
    linarith


private theorem scaled_error_tendsto {l : Filter ℕ} {k β : ℕ → ℝ} {κ : ℝ≥0∞}
    {B : ℝ} {σ : ℤ} {L : ℕ → ℂ → ℂ} {K : Set ℂ}
    (hκ : 0 < κ) (hk : Tendsto (fun n => ENNReal.ofReal (k n)) l (𝓝 κ))
    (hkpos : ∀ᶠ n in l, 0 < k n)
    (hβ : Tendsto β l (𝓝 B))
    (hL : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ V ∈ K,
      k n * ‖L n V - (V + Complex.I * ((σ : ℝ) * β n / k n : ℝ))‖ ≤ ε) :
    TendstoUniformlyOn L
      (fun V => V + Complex.I * ((σ : ℝ) * B * (κ⁻¹).toReal : ℝ)) l K := by
  have hinv := (ENNReal.continuousAt_toReal (ENNReal.inv_ne_top.mpr hκ.ne')).tendsto.comp
    (tendsto_inv_iff.mpr hk)
  have hinv' : Tendsto (fun n => (k n)⁻¹) l (𝓝 (κ⁻¹).toReal) :=
    hinv.congr' (hkpos.mono fun n hn => by
      change ((ENNReal.ofReal (k n))⁻¹).toReal = _
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hn.le])
  have hs : Tendsto (fun n => Complex.I * ((σ : ℝ) * β n / k n : ℝ)) l
      (𝓝 (Complex.I * ((σ : ℝ) * B * (κ⁻¹).toReal : ℝ))) := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      ((Complex.continuous_ofReal.tendsto _).comp ((hβ.const_mul (σ : ℝ)).mul hinv')).const_mul
        Complex.I
  obtain ⟨c, hc, hck⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < κ := by
    by_cases ht : κ = ∞
    · exact ⟨1, zero_lt_one, ht ▸ ENNReal.ofReal_lt_top⟩
    · have hp := ENNReal.toReal_pos hκ.ne' ht
      refine ⟨κ.toReal / 2, half_pos hp, ?_⟩
      calc
        ENNReal.ofReal (κ.toReal / 2) < ENNReal.ofReal κ.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff hp).mpr (half_lt_self hp)
        _ = κ := ENNReal.ofReal_toReal ht
  have hck' : ∀ᶠ n in l, c ≤ k n := by
    filter_upwards [hk.eventually (Ioi_mem_nhds hck)] with n hn
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1.le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hck', hL (c * (ε / 2)) (by positivity),
    (Metric.tendsto_nhds.mp hs) (ε / 2) (half_pos hε)] with n hn hstep hshift V hV
  have hstep' := hstep V hV
  have hbound : ‖L n V - (V + Complex.I * ((σ : ℝ) * β n / k n : ℝ))‖ ≤ ε / 2 := by
    apply (mul_le_mul_iff_right₀ hc).mp
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans hstep'
  have ht := dist_triangle (V + Complex.I * ((σ : ℝ) * B * (κ⁻¹).toReal : ℝ))
    (V + Complex.I * ((σ : ℝ) * β n / k n : ℝ)) (L n V)
  rw [dist_add_left] at ht
  have hstepDist : dist (V + Complex.I * ((σ : ℝ) * β n / k n : ℝ)) (L n V) ≤ ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact hbound
  rw [dist_comm] at hshift
  exact ht.trans_lt (by linarith)

private def ConvergentLogLift (l : Filter ℕ) (f : ℂ → ℂ) (Λ : ℕ → ℂ → ℂ)
    (u : ℕ → ℕ) (L : ℕ → ℂ → ℂ) (s : ℂ) : Prop :=
  LogLift l f u Λ L ∧
    ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
      TendstoUniformlyOn L (fun V => V + s) l K

private theorem compose_log_lifts {l : Filter ℕ} {f : ℂ → ℂ} {Λ : ℕ → ℂ → ℂ}
    {u v : ℕ → ℕ} {L M : ℕ → ℂ → ℂ} {s t : ℂ}
    (hL : ConvergentLogLift l f Λ u L s) (hM : ConvergentLogLift l f Λ v M t)
    (ht : t.re = 0) :
    ConvergentLogLift l f Λ (fun n => u n + v n) (fun n V => L n (M n V)) (t + s) := by
  have enlarge {K : Set ℂ} (hK : IsCompact K) (hKP : K ⊆ depthHalfPlane) :
      ∃ K' : Set ℂ, IsCompact K' ∧ K' ⊆ depthHalfPlane ∧
        ∀ᶠ n in l, MapsTo (M n) K K' := by
    let Kt := (fun V : ℂ => V + t) '' K
    have hKt : IsCompact Kt := hK.image (continuous_id.add_const t)
    have hKtP : Kt ⊆ depthHalfPlane := by
      rintro _ ⟨V, hV, rfl⟩
      change 0 < (V + t).re
      simpa only [Complex.add_re, ht, add_zero] using (show 0 < V.re from hKP hV)
    obtain ⟨r, hr, hsub⟩ := hKt.exists_cthickening_subset_open isOpen_depthHalfPlane hKtP
    refine ⟨Metric.cthickening r Kt, hKt.cthickening, hsub, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hM.2 hK hKP) r hr] with n hn V hV
    apply Metric.closedBall_subset_cthickening (mem_image_of_mem _ hV) r
    change dist (M n V) (V + t) ≤ r
    rw [dist_comm]
    exact (hn V hV).le
  refine ⟨?_, ?_⟩
  · intro K hK hKP
    obtain ⟨K', hK', hK'P, hmap⟩ := enlarge hK hKP
    filter_upwards [hM.1 hK hKP, hL.1 hK' hK'P, hmap] with n hMn hLn hmapn V hV
    obtain ⟨_, hMd, hMe⟩ := hMn V hV
    obtain ⟨hLp, hLd, hLe⟩ := hLn (M n V) (hmapn hV)
    refine ⟨hLp, hLd.comp V hMd, ?_⟩
    rw [Function.iterate_add_apply, hMe, hLe]
  · intro K hK hKP
    obtain ⟨K', hK', hK'P, hmap⟩ := enlarge hK hKP
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hmap, Metric.tendstoUniformlyOn_iff.mp (hL.2 hK' hK'P) (ε / 2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp (hM.2 hK hKP) (ε / 2) (half_pos hε)] with n hn hLn hMn V hV
    have hdist := dist_triangle (V + (t + s)) (M n V + s) (L n (M n V))
    rw [← add_assoc, dist_add_right] at hdist
    rw [← add_assoc]
    exact hdist.trans_lt ((add_lt_add (hMn V hV) (hLn (M n V) (hn hV))).trans_eq (add_halves ε))

private theorem identity_log_lift (l : Filter ℕ) (f : ℂ → ℂ) (Λ : ℕ → ℂ → ℂ) :
    ConvergentLogLift l f Λ (fun _ => 0) (fun _ V => V) 0 := by
  refine ⟨fun _ _ hKP => Eventually.of_forall fun n V hV => ⟨hKP hV, differentiableAt_id, rfl⟩,
    fun K _ _ => ?_⟩
  simp only [add_zero]
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall
    fun _ V _ => by rwa [dist_self]

private theorem power_log_lift {l : Filter ℕ} {f : ℂ → ℂ} {Λ : ℕ → ℂ → ℂ}
    {u : ℕ → ℕ} {L : ℕ → ℂ → ℂ} {s : ℂ}
    (hL : ConvergentLogLift l f Λ u L s) (hs : s.re = 0) (m : ℕ) :
    ∃ M : ℕ → ℂ → ℂ, ConvergentLogLift l f Λ (fun n => m * u n) M (m • s) := by
  induction m with
  | zero =>
    exact ⟨_, by simpa using identity_log_lift l f Λ⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨_, by simpa only [Nat.succ_mul, succ_nsmul, add_comm s (m • s)] using compose_log_lifts hM hL hs⟩

theorem logarithmic_iterates : logarithmic_iterates_type := by
  intro l D φ inv H z f σ p q a b A B κ hD hz hρ hκ hκlim hf ha hrotp m j hq
  let Λ n := depthLogChart (φ n) (inv n) (z n)
  let k := depthScale φ H z
  let s (x : ℝ) := Complex.I * ((σ : ℝ) * x * (κ⁻¹).toReal : ℝ)
  have hs (x : ℝ) : (s x).re = 0 := by simp [s, Complex.mul_re]
  have normData := (logarithmic_normalization hD hz hρ).1
  have hk : Tendsto (fun n => ENNReal.ofReal (k n)) l (𝓝 κ) :=
    hκlim.congr' (normData.mono fun _ h => h.2.1)
  have hkpos : ∀ᶠ n in l, 0 < k n := (eventual_radius hD hz hρ).mono fun n hn =>
    mul_pos (div_pos (hD.2.1 n) (by positivity)) (neg_pos.mpr (Real.log_neg hn.1 hn.2))
  obtain ⟨P, hP, hPerr⟩ := logarithmic_return hD hz hρ hκ hκlim hf hrotp
  have hp : ConvergentLogLift l f Λ p P (s A) :=
    ⟨hP, fun _ hK hKP => scaled_error_tendsto hκ hk hkpos ha (hPerr hK hKP)⟩
  obtain ⟨Pm, hPm⟩ := power_log_lift hp (hs A) m
  obtain ⟨Qj, hQj⟩ :
      ∃ Qj, ConvergentLogLift l f Λ (fun n => j * q n) Qj (j • s (-B)) := by
    by_cases hzero : j = 0
    · subst j
      exact ⟨_, by simpa using identity_log_lift l f Λ⟩
    · obtain ⟨hb, hrotq⟩ := hq hzero
      obtain ⟨Q, hQ, hQerr⟩ := logarithmic_return hD hz hρ hκ hκlim hf hrotq
      have hq' : ConvergentLogLift l f Λ q Q (s (-B)) :=
        ⟨hQ, fun _ hK hKP => scaled_error_tendsto hκ hk hkpos hb.neg (hQerr hK hKP)⟩
      exact power_log_lift hq' (hs (-B)) j
  have hj : (j • s (-B)).re = 0 := by simp [nsmul_eq_mul, Complex.mul_re, hs]
  refine ⟨fun n V => Pm n (Qj n V), ?_⟩
  have h := compose_log_lifts hPm hQj hj
  have hsum : j • s (-B) + m • s A = s (m * A - j * B) := by
    simp only [s, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum] at h
  exact h

end YeChenExp
