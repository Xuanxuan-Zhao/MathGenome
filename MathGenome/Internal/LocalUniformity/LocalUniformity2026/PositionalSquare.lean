import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PositionalSquare
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

open MeasureTheory Set
open scoped BigOperators FourierTransform ContDiff

namespace LocalUniformity.PositionalSquare

open PositionalSquareSpec
open GinvSpec (angularFourier)

noncomputable section

private theorem twoPi_pos : 0 < 2 * Real.pi := by positivity

private theorem angular_eq_fourierInv (f : ℝ → ℂ) (w : ℝ) :
    angularFourier f w = 𝓕⁻ f (w / (2 * Real.pi)) := by
  rw [angularFourier, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, mul_comm (Complex.exp _)]
  congr 2
  have h : 2 * Real.pi * (t * (w / (2 * Real.pi))) = t * w := by
    field_simp [twoPi_pos.ne']
  simp [mul_comm (w / _) t, h, Complex.ofReal_mul]

private theorem integrable_phase_mul {f : ℝ → ℂ} (hf : Integrable f) (w : ℝ) :
    Integrable (fun t : ℝ => f t * Complex.exp ((↑(t * w) : ℂ) * Complex.I)) := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (by fun_prop))
  exact Filter.Eventually.of_forall fun t => by
    change ‖f t * Complex.exp ((↑(t * w) : ℂ) * Complex.I)‖ ≤ ‖f t‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem inverse_bump_integral (g : ContDiffBump (0 : ℝ))
    (G : SchwartzMap ℝ ℂ) (hG : ∀ y, G y = (g y : ℂ)) (t : ℝ) :
    (𝓕⁻ G) t = Complex.ofReal (∫ y : ℝ, g y * Real.cos (2 * Real.pi * (y * t))) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [real_inner_comm, Real.inner_apply, smul_eq_mul, hG]
  let f : ℝ → ℂ := fun y =>
    (g y : ℂ) * Complex.exp ((↑(y * (2 * Real.pi * t)) : ℂ) * Complex.I)
  have hg : Integrable (fun y => (g y : ℂ)) := by
    rw [← show (⇑G : ℝ → ℂ) = _ from funext hG]
    exact G.integrable
  have hf : Integrable f := integrable_phase_mul hg _
  have he : (∫ y : ℝ, Complex.exp ((↑(2 * Real.pi * (t * y)) : ℂ) * Complex.I) *
      (g y : ℂ)) = ∫ y, f y := by
    congr 1
    funext y
    simp only [f, mul_comm (Complex.exp _) (g y : ℂ)]
    have hh : 2 * Real.pi * (t * y) = y * (2 * Real.pi * t) := by ring
    rw [hh]
  rw [he]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    change RCLike.re (∫ y, f y) = _
    rw [← integral_re hf]
    apply integral_congr_ae
    filter_upwards with y
    change (f y).re = _
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    rw [show y * (2 * Real.pi * t) = 2 * Real.pi * (y * t) by ring]
  · rw [Complex.ofReal_im]
    change RCLike.im (∫ y, f y) = 0
    rw [← integral_im hf]
    change (∫ y, (f y).im) = 0
    have hneg : (∫ y, (f (-y)).im) = ∫ y, (f y).im := by
      simpa [div_neg_eq_neg_div] using
        (Measure.integral_comp_div (fun y => (f y).im) (-1 : ℝ))
    have hodd (y : ℝ) : (f (-y)).im = -(f y).im := by
      simp only [f, g.neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.exp_ofReal_mul_I_im, neg_mul, Real.sin_neg, mul_neg]
    simp_rw [hodd, integral_neg] at hneg
    linarith

/-- A nonnegative, angularly band-limited Schwartz majorant of a compact interval. -/
theorem bandlimitedMajorant : majorantStatement := by
  intro a b
  let R : ℝ := 1 + |a| + |b|
  let P : ℝ := 2 * Real.pi
  have hP : 0 < P := twoPi_pos
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg a, abs_nonneg b]
  let d : ℝ := 1 / (4 * P * R)
  have hd : 0 < d := by positivity
  have hd_eq : P * d * R = 1 / 4 := by dsimp [d]; field_simp
  let g : ContDiffBump (0 : ℝ) := ⟨d / 2, d, by positivity, by linarith⟩
  let G₀ : SchwartzMap ℝ ℝ := g.hasCompactSupport.toSchwartzMap g.contDiff
  let G : SchwartzMap ℝ ℂ := G₀.postcompCLM Complex.ofRealCLM
  have hG (y : ℝ) : G y = (g y : ℂ) := rfl
  let F : SchwartzMap ℝ ℂ := 𝓕 G
  let H : SchwartzMap ℝ ℝ := F.postcompCLM Complex.reCLM
  have hFc (t : ℝ) : F t = Complex.ofReal (∫ y : ℝ, g y * Real.cos (P * (y * t))) := by
    have hh := inverse_bump_integral g G hG (-t)
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
      ← SchwartzMap.fourier_coe] at hh
    simpa [F, P, mul_neg, Real.cos_neg] using hh
  have hH (t : ℝ) : H t = ∫ y : ℝ, g y * Real.cos (P * (y * t)) := by
    change (F t).re = _
    rw [hFc, Complex.ofReal_re]
  have hF (t : ℝ) : (H t : ℂ) = F t := by
    rw [hH, hFc]
  let m : ℝ := (∫ y : ℝ, g y) / 2
  have hg0 : g 0 = 1 := g.one_of_mem_closedBall (by simpa using (by positivity : 0 ≤ d / 2))
  have hm : 0 < m := by
    dsimp [m]
    apply div_pos _ (by norm_num)
    exact g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      g.hasCompactSupport g.nonneg' (by rw [hg0]; norm_num)
  have hzero {y : ℝ} (hy : d ≤ |y|) : g y = 0 :=
    g.zero_of_le_dist (by simpa [g, Real.dist_eq] using hy)
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : m ≤ H t := by
    rw [hH, show m = ∫ y : ℝ, (1 / 2 : ℝ) * g y by
      rw [integral_const_mul]; dsimp [m]; ring]
    have h1 : Integrable (fun y : ℝ => (1 / 2 : ℝ) * g y) := G₀.integrable.const_mul _
    have h2 : Integrable (fun y : ℝ => g y * Real.cos (P * (y * t))) := by
      apply (G₀.integrable (μ := volume)).norm.mono'
        (g.continuous.aestronglyMeasurable.mul (by fun_prop))
      exact Filter.Eventually.of_forall fun y => by
        change ‖g y * Real.cos (P * (y * t))‖ ≤ ‖g y‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [Real.norm_eq_abs] using
          (Real.abs_cos_le_one (P * (y * t))))
    refine integral_mono h1 h2 fun y => ?_
    by_cases hy : d ≤ |y|
    · simp [hzero hy]
    have htR : |t| ≤ R := by
      rw [abs_le]
      dsimp [R]
      exact ⟨by linarith [ht.1, neg_abs_le a, abs_nonneg b],
        by linarith [ht.2, le_abs_self b, abs_nonneg a]⟩
    have hp : |P * (y * t)| ≤ 1 := by
      rw [abs_mul P (y * t), abs_mul y t, abs_of_pos hP, ← mul_assoc]
      calc
        P * |y| * |t| ≤ P * d * R :=
          mul_le_mul (mul_le_mul_of_nonneg_left (le_of_not_ge hy) hP.le)
            htR (abs_nonneg _) (by positivity)
        _ ≤ 1 := by linarith
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (P * (y * t)) := by
      have hs : (P * (y * t)) ^ 2 ≤ 1 := by
        have hhp := abs_le.mp hp
        nlinarith [mul_nonneg (show 0 ≤ 1 - P * (y * t) by linarith)
          (show 0 ≤ 1 + P * (y * t) by linarith)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := P * (y * t))]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hcos g.nonneg
  let W : SchwartzMap ℝ ℝ := (m ^ 2)⁻¹ • SchwartzMap.pairing
    (ContinuousLinearMap.mul ℝ ℝ) H H
  have hW (t : ℝ) : W t = (m ^ 2)⁻¹ * (H t) ^ 2 := by
    simp [W, SchwartzMap.pairing_apply_apply, pow_two]
  refine ⟨W, fun t => by rw [hW]; positivity, fun t ht => ?_, ?_⟩
  · rw [hW, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [hbound t ht, mul_nonneg (sub_nonneg.mpr (hbound t ht)) (by linarith [hbound t ht] : 0 ≤ H t + m)]
  · let B := ContinuousLinearMap.mul ℂ ℂ
    let K := SchwartzMap.convolution B G G
    have hWc : (fun t => (W t : ℂ)) = ⇑(((m ^ 2)⁻¹ : ℝ) • (𝓕 K)) := by
      have hK : (𝓕 K : SchwartzMap ℝ ℂ) = SchwartzMap.pairing B F F := by
        exact SchwartzMap.fourier_convolution B G G
      rw [hK]
      funext t
      simp [hW, hF, SchwartzMap.pairing_apply_apply, B, pow_two, Complex.real_smul]
    apply closure_minimal _ isClosed_Icc
    intro w hw
    by_contra hwin
    have habs : 1 < |w| := by
      by_contra! h
      exact hwin (abs_le.mp h)
    have hwd : 2 * d < |w / P| := by
      rw [abs_div, abs_of_pos hP, lt_div_iff₀ hP]
      have hpd : P * d ≤ P * d * R := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ P * d)
      linarith
    have hk : K ((w / P)) = 0 := by
      rw [SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
      apply integral_eq_zero_of_ae
      filter_upwards with y
      simp only [B, ContinuousLinearMap.mul_apply', hG]
      by_cases hy : d ≤ |y|
      · simp [hzero hy]
      · have ht : d ≤ |(w / P) - y| := by
          have htri := abs_add_le ((w / P) - y) y
          rw [sub_add_cancel] at htri
          linarith
        simp [hzero ht]
    apply hw
    rw [angular_eq_fourierInv, hWc, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_smul, FourierTransform.fourierInv_fourier_eq]
    change ((m ^ 2)⁻¹ : ℝ) • K ((w / P)) = 0
    rw [hk, smul_zero]

private def phase (t w : ℝ) : ℂ := Complex.exp ((↑(t * w) : ℂ) * Complex.I)

private theorem norm_phase (t w : ℝ) : ‖phase t w‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

open scoped ComplexConjugate in
private theorem phase_mul_conj (t w z : ℝ) :
    phase t w * conj (phase t z) = phase t (w - z) := by
  rw [phase, phase, phase, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem close_sum_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (c : ι → ℂ)
    (D : ℝ)
    (hD : ∀ i ∈ s, ((s.filter fun j => |w i - w j| ≤ 1).card : ℝ) ≤ D) :
    (∑ i ∈ s, ∑ j ∈ s, if |w i - w j| ≤ 1 then ‖c i‖ * ‖c j‖ else 0)
      ≤ D * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  let e (i j : ι) : ℝ := if |w i - w j| ≤ 1 then ‖c i‖ ^ 2 else 0
  have hsym (i j : ι) : |w i - w j| = |w j - w i| := abs_sub_comm _ _
  have hrow : ∀ i ∈ s, (∑ j ∈ s, e i j) ≤ D * ‖c i‖ ^ 2 := by
    intro i hi
    simp only [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hD i hi) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (e i j + e j i) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [e, ← hsym i j]
      split <;> rename_i h
      · nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]
      · norm_num
    _ = ∑ i ∈ s, ∑ j ∈ s, e i j := by
      simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => e j i)]
      ring
    _ ≤ D * ∑ i ∈ s, ‖c i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hrow

open scoped ComplexConjugate in
private theorem centeredMeanSquare {ι : Type*} (W : SchwartzMap ℝ ℝ)
    (hW : ∀ t, 0 ≤ W t) (hmajor : ∀ t ∈ Icc (-1 : ℝ) 1, 1 ≤ W t)
    (hfreq : tsupport (angularFourier fun t => (W t : ℂ)) ⊆ Icc (-1 : ℝ) 1)
    (s : Finset ι) (w : ι → ℝ) (c : ι → ℂ) (D : ℝ)
    (hD : ∀ i ∈ s, ((s.filter fun j => |w i - w j| ≤ 1).card : ℝ) ≤ D) :
    (∫ t in Icc (-1 : ℝ) 1, ‖∑ i ∈ s, c i * phase t (w i)‖ ^ 2)
      ≤ (∫ t : ℝ, W t) * D * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  let Z (t : ℝ) := ∑ i ∈ s, c i * phase t (w i)
  let F := angularFourier (fun t => (W t : ℂ))
  let E (i j : ι) (t : ℝ) := (c i * conj (c j)) *
    ((W t : ℂ) * phase t (w i - w j))
  have hWint : Integrable W := W.integrable
  have hg (z : ℝ) : Integrable (fun t => (W t : ℂ) * phase t z) :=
    integrable_phase_mul hWint.ofReal z
  have hE (i j : ι) : Integrable (E i j) := (hg _).const_mul _
  have hpoint (t : ℝ) :
      ((W t * ‖Z t‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ∑ j ∈ s, E i j t := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    dsimp only [Z]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [E, map_mul]
    rw [show (W t : ℂ) * (c i * phase t (w i) * (conj (c j) * conj (phase t (w j)))) =
      c i * conj (c j) * ((W t : ℂ) * (phase t (w i) * conj (phase t (w j)))) by ring,
      phase_mul_conj]
  have hiC : Integrable (fun t => ((W t * ‖Z t‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [hpoint]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hE i j
  have hi : Integrable (fun t => W t * ‖Z t‖ ^ 2) := by
    exact hiC.re
  have hF (z : ℝ) : F z = ∫ t : ℝ, (W t : ℂ) * phase t z := by
    simp only [F, angularFourier, phase, Complex.ofReal_mul]
  have hkernel (z : ℝ) : ‖F z‖ ≤ ∫ t : ℝ, W t := by
    rw [hF]
    apply (norm_integral_le_integral_norm _).trans_eq
    congr 1
    funext t
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hW t)]
  have hK0 (z : ℝ) (hz : ¬ |z| ≤ 1) : F z = 0 := by
    by_contra hn
    have hmem : z ∈ tsupport F := subset_closure hn
    exact hz (abs_le.mpr (hfreq hmem))
  have hmass : 0 ≤ ∫ t : ℝ, W t := integral_nonneg hW
  have hrow (i j : ι) :
      ‖c i * conj (c j) * F (w i - w j)‖ ≤
        (∫ t : ℝ, W t) * (if |w i - w j| ≤ 1 then ‖c i‖ * ‖c j‖ else 0) := by
    by_cases h : |w i - w j| ≤ 1
    · rw [ite_eq_left h, norm_mul, norm_mul, Complex.norm_conj, mul_comm (∫ t : ℝ, W t)]
      exact mul_le_mul_of_nonneg_left (hkernel _) (by positivity)
    · simp [ite_eq_right h, hK0 _ h]
  have hcont : Continuous fun t => ‖Z t‖ ^ 2 := by
    dsimp [Z, phase]
    fun_prop
  calc
    _ ≤ ∫ t : ℝ in Icc (-1 : ℝ) 1, W t * ‖Z t‖ ^ 2 := by
      apply setIntegral_mono_on (hcont.continuousOn.integrableOn_compact isCompact_Icc)
        hi.integrableOn measurableSet_Icc
      intro t ht
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hmajor t ht) (sq_nonneg ‖Z t‖)
    _ ≤ ∫ t : ℝ, W t * ‖Z t‖ ^ 2 :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => mul_nonneg (hW t) (sq_nonneg _))
    _ = ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * F (w i - w j)‖ := by
      have he : Complex.ofReal (∫ t : ℝ, W t * ‖Z t‖ ^ 2) =
          ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * F (w i - w j) := by
        rw [← integral_complex_ofReal]
        simp_rw [hpoint]
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hE i j)]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hE i j)]
        apply Finset.sum_congr rfl
        intro j _
        simp only [E, integral_const_mul]
        rw [hF]
      rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact integral_nonneg fun t => mul_nonneg (hW t) (sq_nonneg _)
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖c i * conj (c j) * F (w i - w j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      have hh := Finset.sum_le_sum
        (fun i (_ : i ∈ s) => Finset.sum_le_sum fun j (_ : j ∈ s) => hrow i j)
      simp only [← Finset.mul_sum] at hh
      rw [mul_assoc]
      exact hh.trans (mul_le_mul_of_nonneg_left (close_sum_le s w c D hD) hmass)

private theorem card_on_interval {ι : Type*} (s : Finset ι) (x : ι → ℝ) (M : ℕ)
    (hM : ∀ y : ℝ, (s.filter fun i => x i ∈ Ico y (y + 1)).card ≤ M)
    (a : ℝ) (n : ℕ) : (s.filter fun i => x i ∈ Ico a (a + n)).card ≤ n * M := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let p := s.filter fun i => x i ∈ Ico a (a + n)
    let q := s.filter fun i => x i ∈ Ico (a + n) (a + n + 1)
    have hsub : (s.filter fun i => x i ∈ Ico a (a + (n + 1 : ℕ))) ⊆ p ∪ q := by
      intro i hi
      obtain ⟨his, hil, hiu⟩ := Finset.mem_filter.mp hi
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hiu
      by_cases h : x i < a + n
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨his, hil, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨his, le_of_not_gt h, hiu⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le p q).trans
      (by simpa [Nat.add_mul, p, q] using Nat.add_le_add ih (hM (a + n))))

private theorem log_gap_bound {x y U T : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hU : x ≤ U ∧ y ≤ U) (hT : 0 < T)
    (hgap : |T * Real.log x - T * Real.log y| ≤ 1) : |x - y| ≤ U / T := by
  have hdiff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hbU : b ≤ U)
      (h : T * Real.log b - T * Real.log a ≤ 1) : b - a ≤ U / T := by
    have hl := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at hl
    have h1 : b - a ≤ b * (Real.log b - Real.log a) := by
      have hh : (a / b - 1) * b = a - b := by field_simp
      have hh' := mul_le_mul_of_nonneg_right hl hb.le
      rw [hh] at hh'
      linarith
    have h2 : Real.log b - Real.log a ≤ 1 / T := by
      rw [le_div_iff₀ hT]
      linarith
    calc
      b - a ≤ b * (Real.log b - Real.log a) := h1
      _ ≤ b * (1 / T) := mul_le_mul_of_nonneg_left h2 hb.le
      _ ≤ U / T := by simpa [div_eq_mul_inv] using
        (mul_le_mul_of_nonneg_right hbU (by positivity : 0 ≤ 1 / T))
  rw [abs_le]
  exact ⟨by linarith [hdiff x y hx hy hU.2 (by linarith [(abs_le.mp hgap).1])],
    hdiff y x hy hx hU.1 (abs_le.mp hgap).2⟩

/-- The translated mean-square estimate for a finite family of positions. -/
theorem positionalMeanSquare : meanSquareStatement := by
  intro A B hA hAB
  have hB := hA.trans_le hAB
  obtain ⟨W, hW, hmajor, hfreq⟩ := bandlimitedMajorant (-1) 1
  let K : ℝ := 1 + ∫ t : ℝ, W t
  have hmass : 0 ≤ ∫ t : ℝ, W t := integral_nonneg hW
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K * (2 + 2 * B), by positivity, ?_⟩
  intro ι s x c N M v T hN hT hx hM
  have hT0 : 0 < T := by linarith
  let w (i : ι) := T * Real.log (x i)
  let d (i : ι) := c i * phase v (Real.log (x i))
  let r : ℝ := B * N / T
  have hr : 0 ≤ r := by positivity
  let n : ℕ := ⌈2 * r⌉₊ + 1
  have hn : 2 * r < (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.le_ceil (2 * r)]
  have hn' : (n : ℝ) ≤ 2 * r + 2 := by
    dsimp [n]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * r by positivity)]
  have hcount (i : ι) (hi : i ∈ s) :
      ((s.filter fun j => |w i - w j| ≤ 1).card : ℝ) ≤ (n : ℝ) * M := by
    have hs : (s.filter fun j => |w i - w j| ≤ 1) ⊆
        (s.filter fun j => x j ∈ Ico (x i - r) (x i - r + n)) := by
      intro j hj
      obtain ⟨hjs, hjw⟩ := Finset.mem_filter.mp hj
      have hpos (k : ι) (hk : k ∈ s) : 0 < x k := (mul_pos hA hN).trans_le (hx k hk).1
      have habs := log_gap_bound (hpos i hi) (hpos j hjs)
        ⟨(hx i hi).2, (hx j hjs).2⟩ hT0 hjw
      have hp := abs_le.mp habs
      exact Finset.mem_filter.mpr ⟨hjs, by change _ ≤ _ ∧ _ < _; constructor <;> linarith⟩
    exact_mod_cast (Finset.card_le_card hs).trans (card_on_interval s x M hM (x i - r) n)
  have hscale (t : ℝ) :
      (∑ i ∈ s, d i * phase t (w i)) =
        ∑ i ∈ s, c i * phase (T * t + v) (Real.log (x i)) := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [d, w]
    rw [mul_assoc]
    congr 1
    simp only [phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  let g (t : ℝ) := ‖∑ i ∈ s, c i * phase t (Real.log (x i))‖ ^ 2
  have hchange :
      (∫ t in Icc (v - T) (v + T), g t) =
        T * ∫ t in Icc (-1 : ℝ) 1, ‖∑ i ∈ s, d i * phase t (w i)‖ ^ 2 := by
    simp_rw [hscale]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : v - T ≤ v + T),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change _ = T * ∫ t in (-1 : ℝ)..1, g (T * t + v)
    rw [intervalIntegral.integral_comp_mul_add g hT0.ne' v]
    simp only [smul_eq_mul, mul_neg, mul_one]
    rw [show -T + v = v - T by ring, add_comm T v, ← mul_assoc, mul_inv_cancel₀ hT0.ne', one_mul]
  have hnorm (i : ι) : ‖d i‖ = ‖c i‖ := by
    simp only [d, norm_mul, norm_phase, mul_one]
  have hm : 0 ≤ (M : ℝ) := by positivity
  have hsum : 0 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hfactor : T * (n : ℝ) ≤ (2 + 2 * B) * (T + N) := by
    have hh := mul_le_mul_of_nonneg_left hn' hT0.le
    have he : T * (2 * r + 2) = 2 * B * N + 2 * T := by dsimp [r]; field_simp
    rw [he] at hh
    nlinarith [mul_nonneg hB.le hT0.le]
  simp_rw [← Complex.ofReal_mul]
  change (∫ t in Icc (v - T) (v + T), g t) ≤ _
  rw [hchange]
  calc
    _ ≤ T * ((∫ t : ℝ, W t) * ((n : ℝ) * M) * ∑ i ∈ s, ‖d i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (centeredMeanSquare W hW hmajor hfreq s w d _ hcount) hT0.le
    _ = (∫ t : ℝ, W t) * (T * n) * M * ∑ i ∈ s, ‖c i‖ ^ 2 := by
      simp only [hnorm]
      ring
    _ ≤ _ := by
      rw [show K * (2 + 2 * B) * M * (T + N) = K * ((2 + 2 * B) * (T + N)) * M by ring]
      gcongr
      dsimp [K]
      linarith

end

end LocalUniformity.PositionalSquare
