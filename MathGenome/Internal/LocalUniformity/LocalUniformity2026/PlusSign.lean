import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PlusSign
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SufficientEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Batteries.Tactic.OpenPrivate

open Set MeasureTheory Filter
open scoped Classical ContDiff BigOperators Topology

namespace LocalUniformity.PlusSign

open SufficientEstimatesSpec
open private majorant_zero majorantBound norm_archimedeanTwist
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SufficientEstimates

private theorem cast_majorant {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ) :
    ContDiff ℝ ∞ (fun x => (Φ x : ℂ)) ∧
    HasCompactSupport (fun x => (Φ x : ℂ)) ∧
    tsupport (fun x => (Φ x : ℂ)) ⊆ Ioo (1 / 2 : ℝ) 3 := by
  have hs : Function.support (fun x => (Φ x : ℂ)) = Function.support Φ := by
    ext x
    simp
  have ht : tsupport (fun x => (Φ x : ℂ)) = tsupport Φ := congrArg closure hs
  exact ⟨Complex.ofRealCLM.contDiff.comp hΦ.1, by simpa only [HasCompactSupport, ht] using
    hΦ.2.1, ht ▸ hΦ.2.2.1⟩

private theorem cpow_phase {x : ℝ} (hx : 0 < x) (w : ℝ) :
    (x : ℂ) ^ ((w : ℂ) * Complex.I) = Complex.exp (((w * Real.log x : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    Complex.ofReal_mul]
  congr 1
  ring

private theorem primeSum_eq {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    PrimeKernelSpec.primeSum (fun x => (Φ x : ℂ)) χ P w = primeKernel Φ χ P w := by
  classical
  unfold PrimeKernelSpec.primeSum primeKernel
  rw [tsum_eq_sum (s := primesUpTo (3 * P))]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpp := ((mem_primesUpTo _ _).mp hp).1
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
    simp only [ite_eq_left hpp, characterSequence, archimedeanTwist]
    rw [← Complex.ofReal_natCast, cpow_phase hp₀, Complex.ofReal_mul]
    congr 1
    congr 1
    ring
  · intro p hp
    by_cases hpp : p.Prime
    · have hz : Φ ((p : ℝ) / P) = 0 := majorant_zero hΦ (fun hx =>
        hp ((mem_primesUpTo _ _).mpr ⟨hpp, (div_lt_iff₀ hP).mp hx.2 |>.le⟩))
      simp [hpp, hz]
    · simp [hpp]

private noncomputable def poleDensity (d P w x : ℝ) : ℝ :=
  1 + d * Real.cos (w * Real.log (P * x))

private theorem poleDensity_nonneg {d : ℝ} (hd : d = 0 ∨ d = 1) (P w x : ℝ) :
    0 ≤ poleDensity d P w x := by
  rcases hd with rfl | rfl
  · simp [poleDensity]
  · simpa [poleDensity] using (show 0 ≤ 1 + Real.cos (w * Real.log (P * x)) by
      linarith [Real.neg_one_le_cos (w * Real.log (P * x))])

private theorem continuousOn_density (d : ℝ) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    ContinuousOn (poleDensity d P w) (Ioi 0) := by
  unfold poleDensity
  apply continuousOn_const.add
  apply continuousOn_const.mul
  apply Real.continuous_cos.comp_continuousOn
  apply continuousOn_const.mul
  exact Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id)
    (fun x hx => (mul_pos hP hx).ne')

private theorem pole_re {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    (PrimeKernelSpec.poleTerm (fun x => (Φ x : ℂ)) χ P w).re =
      if χ = 1 then P * (∫ x in Icc (1 / 2 : ℝ) 3,
        Φ x * Real.cos (w * Real.log (P * x))) else 0 := by
  classical
  unfold PrimeKernelSpec.poleTerm
  split_ifs with hc
  · rw [one_mul]
    unfold GinvSpec.mellinTransform mellin
    let f : ℝ → ℂ := fun x => (x : ℂ) ^ ((1 + (w : ℂ) * Complex.I) - 1) • (Φ x : ℂ)
    change (((P : ℂ) ^ (1 + (w : ℂ) * Complex.I)) * ∫ x in Ioi 0, f x).re = _
    have hcut : (∫ x in Ioi (0 : ℝ), f x) = ∫ x in Icc (1 / 2 : ℝ) 3, f x := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      · intro x hx
        exact lt_of_lt_of_le (by norm_num) hx.1
      · intro x hx
        simp [f, majorant_zero hΦ (fun h => hx.2 ⟨h.1.le, h.2.le⟩)]
    rw [hcut, ← integral_const_mul]
    have hf (x : ℝ) (hx : 0 < x) :
        f x = Complex.exp (((w * Real.log x : ℝ) : ℂ) * Complex.I) * (Φ x : ℂ) := by
      dsimp [f]
      rw [add_sub_cancel_left, cpow_phase hx]
    have hcont : ContinuousOn f (Icc (1 / 2 : ℝ) 3) := by
      apply ((Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_const.mul (Real.continuousOn_log.mono
            (fun x hx => (show 0 < x by linarith [hx.1]).ne')))).mul continuousOn_const)).mul
        (Complex.continuous_ofReal.comp_continuousOn hΦ.1.continuous.continuousOn)).congr
      intro x hx
      exact hf x (by linarith [hx.1])
    have hint : IntegrableOn (fun x => (P : ℂ) ^ (1 + (w : ℂ) * Complex.I) * f x)
        (Icc (1 / 2 : ℝ) 3) := (continuousOn_const.mul hcont).integrableOn_compact isCompact_Icc
    have hre : (∫ x in Icc (1 / 2 : ℝ) 3,
        (P : ℂ) ^ (1 + (w : ℂ) * Complex.I) * f x).re =
        ∫ x in Icc (1 / 2 : ℝ) 3, ((P : ℂ) ^ (1 + (w : ℂ) * Complex.I) * f x).re :=
      (integral_re hint).symm
    rw [hre]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hx₀ : 0 < x := by linarith [hx.1]
    dsimp only
    rw [hf x hx₀, Complex.cpow_add _ _ (by exact_mod_cast hP.ne'),
      Complex.cpow_one, cpow_phase hP, mul_assoc, ← mul_assoc
        (Complex.exp (↑(w * Real.log P) * Complex.I)), ← Complex.exp_add,
      ← add_mul, ← Complex.ofReal_add, ← mul_add, ← Real.log_mul hP.ne' hx₀.ne']
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      zero_mul, Complex.exp_ofReal_mul_I_re]
    ring
  · simp

private theorem density_integral_restrict {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {d P w b : ℝ} (hd : d = 0 ∨ d = 1) (hP : 0 < P)
    (hb : 1 ≤ b) (hb' : b ≤ 2) :
    (∫ x in (1 : ℝ)..b, poleDensity d P w x) ≤
      ∫ x in Icc (1 / 2 : ℝ) 3, Φ x * poleDensity d P w x := by
  have hsub : Icc (1 : ℝ) b ⊆ Icc (1 / 2 : ℝ) 3 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hpos : Icc (1 / 2 : ℝ) 3 ⊆ Ioi (0 : ℝ) := by
    intro x hx
    exact lt_of_lt_of_le (by norm_num) hx.1
  have hc := (continuousOn_density d hP w).mono hpos
  have hcf := hΦ.1.continuous.continuousOn.mul hc
  rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc]
  refine (setIntegral_mono_on ((hc.mono hsub).integrableOn_compact isCompact_Icc)
    ((hcf.mono hsub).integrableOn_compact isCompact_Icc) measurableSet_Icc ?_).trans ?_
  · intro x hx
    exact le_mul_of_one_le_left (poleDensity_nonneg hd P w x) (hΦ.2.2.2.2 x ⟨hx.1, hx.2.trans hb'⟩)
  · exact setIntegral_mono_set (hcf.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun x => mul_nonneg (hΦ.2.2.2.1 x) (poleDensity_nonneg hd P w x))
      (Eventually.of_forall hsub)

private theorem paired_density {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {d P w : ℝ} (hd : d = 0 ∨ d = 1) (hP : 0 < P) :
    1 / 4 ≤ (∫ x in Icc (1 / 2 : ℝ) 3, Φ x * poleDensity d P w x) +
      (∫ x in Icc (1 / 2 : ℝ) 3, Φ x * poleDensity d (P ^ 2) w x) := by
  have h₁ := density_integral_restrict (w := w) hΦ hd hP (b := 4 / 3) (by norm_num) (by norm_num)
  have h₂ := density_integral_restrict (w := w) hΦ hd (pow_pos hP 2) (b := (4 / 3) ^ 2)
    (by norm_num) (by norm_num)
  have hsub : uIcc (1 : ℝ) (4 / 3) ⊆ Ioi 0 := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4 / 3)]
    intro x hx
    exact zero_lt_one.trans_le hx.1
  have hc := (continuousOn_density d hP w).mono hsub
  have hs : (fun x : ℝ => x ^ 2) '' uIcc (1 : ℝ) (4 / 3) ⊆ Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact pow_pos (show 0 < x from hsub hx) _
  have hc₂ := (continuousOn_density d (pow_pos hP 2) w).mono hs
  have hd₁ : ∀ x ∈ uIcc (1 : ℝ) (4 / 3),
      HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
    intro x _
    convert hasDerivAt_pow 2 x using 1
    simp
  have heq := intervalIntegral.integral_comp_mul_deriv' hd₁
    ((continuous_const.mul continuous_id).continuousOn) hc₂
  rw [one_pow] at heq
  rw [← heq] at h₂
  simp only [Function.comp_apply] at h₂
  have hi₁ := hc.intervalIntegrable (μ := volume)
  have hi₂ : IntervalIntegrable (fun x => poleDensity d (P ^ 2) w (x ^ 2) * (2 * x))
      volume 1 (4 / 3) :=
    ((hc₂.comp (continuous_pow 2).continuousOn (mapsTo_image _ _)).mul
      (continuous_const.mul continuous_id).continuousOn).intervalIntegrable
  have hlow : (∫ _ : ℝ in (1 : ℝ)..(4 / 3), (3 / 4 : ℝ)) ≤
      (∫ x in (1 : ℝ)..(4 / 3), poleDensity d P w x) +
      (∫ x in (1 : ℝ)..(4 / 3), poleDensity d (P ^ 2) w (x ^ 2) * (2 * x)) := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const (hi₁.add hi₂)
    intro x hx
    have hx₀ : 0 < x := zero_lt_one.trans_le hx.1
    have hmul : P ^ 2 * x ^ 2 = (P * x) ^ 2 := by ring
    have he : w * Real.log (P ^ 2 * x ^ 2) = 2 * (w * Real.log (P * x)) := by
      rw [hmul, Real.log_pow]
      push_cast
      ring
    have hnon := poleDensity_nonneg hd (P ^ 2) w (x ^ 2)
    have hwt : poleDensity d (P ^ 2) w (x ^ 2) ≤
        poleDensity d (P ^ 2) w (x ^ 2) * (2 * x) :=
      le_mul_of_one_le_right hnon (by linarith [hx.1])
    change (3 / 4 : ℝ) ≤ _
    rcases hd with rfl | rfl
    · norm_num [poleDensity] at *
      linarith [hx.1]
    · simp only [poleDensity, one_mul, he, Real.cos_two_mul] at hwt ⊢
      nlinarith [sq_nonneg (Real.cos (w * Real.log (P * x)) + 1 / 4)]
  norm_num [intervalIntegral.integral_const] at hlow
  linarith

private noncomputable def primeNumerator {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (w : ℝ) (p : ℕ) : ℝ :=
  1 + (characterTwist χ w p).re

private theorem numerator_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : ℝ) (p : ℕ) : 0 ≤ primeNumerator χ w p := by
  have h := Complex.abs_re_le_norm (characterTwist χ w p)
  rw [characterTwist, norm_mul, norm_archimedeanTwist, mul_one] at h
  change 0 ≤ 1 + (characterTwist χ w p).re
  rw [characterTwist]
  linarith [(abs_le.mp (h.trans (χ.norm_le_one _))).1]

private noncomputable def normalizedBlock (Φ : ℝ → ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (P w : ℝ) : ℝ :=
  (∑ p ∈ primesUpTo (3 * P), Φ ((p : ℝ) / P) * Real.log p * primeNumerator χ w p) / P

private theorem normalizedBlock_eq (Φ : ℝ → ℝ) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (P w : ℝ) :
    normalizedBlock Φ χ P w =
      ((primeKernel Φ (1 : DirichletCharacter ℂ 1) P 0).re +
        (primeKernel Φ χ P w).re) / P := by
  unfold normalizedBlock primeKernel
  congr 1
  simp only [Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hχ : characterSequence (1 : DirichletCharacter ℂ 1) p = 1 := by
    unfold characterSequence
    rw [Subsingleton.elim (p : ZMod 1) 1]
    exact map_one _
  rw [hχ]
  simp [primeNumerator, characterTwist, archimedeanTwist, Complex.mul_re, Complex.mul_im,
    -Complex.natCast_log]
  ring

private theorem small_error {ρ D C : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
      C * (P ^ (1 - ρ) * (D * Real.log P) +
        Real.sqrt P * Real.log (2 * P) ^ 2) ≤ P / 32 := by
  have hlim : Tendsto (fun P : ℝ =>
      C * (D / (ρ / 2) * P ^ (-(ρ / 2)) + 256 * P ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_neg_atTop (show 0 < ρ / 2 by positivity)).const_mul
      (D / (ρ / 2))
    have h₂ := (tendsto_rpow_neg_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).const_mul 256
    simpa using (h₁.add h₂).const_mul C
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show 0 < (1 / 32 : ℝ) by norm_num)))
  refine ⟨max 2 P₀, le_max_left _ _, fun P hP => ?_⟩
  have hP₂ : 2 ≤ P := (le_max_left _ _).trans hP
  have hp : 0 < P := by linarith
  have hlog := Real.log_le_rpow_div hp.le (show 0 < ρ / 2 by positivity)
  have hlog' := Real.log_le_rpow_div hp.le (show 0 < (1 / 8 : ℝ) by norm_num)
  have hlog₂ : Real.log (2 * P) ≤ 16 * P ^ (1 / 8 : ℝ) := calc
    _ = Real.log 2 + Real.log P := Real.log_mul (by norm_num) hp.ne'
    _ ≤ 2 * Real.log P := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hP₂]
    _ ≤ _ := by linarith
  have h₁ : P ^ (1 - ρ) * (D * Real.log P) ≤
      P * (D / (ρ / 2) * P ^ (-(ρ / 2))) := calc
    _ ≤ P ^ (1 - ρ) * (D * (P ^ (ρ / 2) / (ρ / 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hD) (by positivity)
    _ = (D / (ρ / 2)) * (P ^ (1 - ρ) * P ^ (ρ / 2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hp, mul_left_comm, show P * P ^ (-(ρ / 2)) =
        P ^ (1 + -(ρ / 2)) by nth_rw 1 [← Real.rpow_one P]; rw [← Real.rpow_add hp]]
      congr 2
      ring
  have h₂ : Real.sqrt P * Real.log (2 * P) ^ 2 ≤ P * (256 * P ^ (-(1 / 4 : ℝ))) := calc
    _ ≤ Real.sqrt P * (16 * P ^ (1 / 8 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Real.log_nonneg (by linarith)) hlog₂ _) (Real.sqrt_nonneg _)
    _ = 256 * (P ^ (1 / 2 : ℝ) * (P ^ (1 / 8 : ℝ) * P ^ (1 / 8 : ℝ))) := by
      rw [Real.sqrt_eq_rpow]
      ring
    _ = _ := by
      rw [← Real.rpow_add hp, ← Real.rpow_add hp, mul_left_comm,
        show P * P ^ (-(1 / 4 : ℝ)) = P ^ (1 + -(1 / 4 : ℝ)) by
          nth_rw 1 [← Real.rpow_one P]; rw [← Real.rpow_add hp]]
      norm_num
  calc
    _ ≤ P * (C * (D / (ρ / 2) * P ^ (-(ρ / 2)) + 256 * P ^ (-(1 / 4 : ℝ)))) := by
      rw [mul_left_comm P C, mul_add P]
      exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC
    _ ≤ _ := by
      exact (mul_le_mul_of_nonneg_left (hP₀ P ((le_max_right _ _).trans hP)).le hp.le).trans_eq
        (by ring)

private theorem height_bound {Q A L X P : ℝ} (hQ : 1 ≤ Q) (hA : 1 ≤ A)
    (hX : 1 ≤ X) (hP : 2 ≤ P) (hL : Real.log X ≤ L * Real.log P)
    {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ Q) {w : ℝ} (hw : |w| ≤ X ^ A) :
    Real.log (2 * q * (3 + |w|)) ≤
      (Real.log (8 * Q) / Real.log 2 + A * L) * Real.log P := by
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  have hQ₀ : 0 < Q := by linarith
  have hX₀ : 0 < X := by linarith
  have hpow := Real.one_le_rpow hX (show 0 ≤ A by linarith)
  have hmono : (2 : ℝ) * q * (3 + |w|) ≤ (8 * Q) * X ^ A := calc
    _ ≤ (2 * Q) * (3 + |w|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (2 * Q) * (4 * X ^ A) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring
  calc
    _ ≤ Real.log ((8 * Q) * X ^ A) := Real.log_le_log (by positivity) hmono
    _ = Real.log (8 * Q) + A * Real.log X := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hX₀]
    _ ≤ _ := by
      have hc : 0 ≤ Real.log (8 * Q) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hP) hc
      have hi := mul_le_mul_of_nonneg_left hL (show 0 ≤ A by linarith)
      have he : Real.log (8 * Q) / Real.log 2 * Real.log 2 = Real.log (8 * Q) :=
        div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne'
      rw [he] at hh
      rw [add_mul, mul_assoc]
      linarith

private theorem normalized_estimate {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {Q A L : ℝ} (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hL : 0 ≤ L) :
    ∃ P₀ : ℝ, 2 ≤ P₀ ∧ ∀ (X P : ℝ), 1 ≤ X → P₀ ≤ P →
      Real.log X ≤ L * Real.log P →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (w : ℝ),
        (q : ℝ) ≤ Q → |w| ≤ X ^ A →
        (∫ x in Icc (1 / 2 : ℝ) 3, Φ x *
          poleDensity (if χ = 1 then 1 else 0) P w x) - 1 / 16 ≤
            normalizedBlock Φ χ P w := by
  classical
  obtain ⟨hdiff, hcompact, hsupp⟩ := cast_majorant hΦ
  have hΔ : 0 < WidthSpec.delta := by norm_num [WidthSpec.delta]
  have hρ : 0 < WidthSpec.rho0 WidthSpec.delta := by
    norm_num [WidthSpec.rho0, WidthSpec.delta]
  obtain ⟨C, hC, hest⟩ := PrimeKernel.smoothedEstimate WidthSpec.delta hΔ le_rfl
    (fun x => (Φ x : ℂ)) hdiff hcompact hsupp
  let D := Real.log (8 * Q) / Real.log 2 + A * L
  have hD : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (div_nonneg (Real.log_nonneg (by linarith))
      (Real.log_pos (by norm_num)).le) (mul_nonneg (by linarith) hL)
  obtain ⟨P₀, hP₀, herr⟩ := small_error hρ hD hC
  refine ⟨P₀, hP₀, fun X P hX hP hlog q _ χ w hq hw => ?_⟩
  have hP₂ := hP₀.trans hP
  have hp : 0 < P := by linarith
  have he (r : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r) (v : ℝ)
      (hr : (r : ℝ) ≤ Q) (hv : |v| ≤ X ^ A) :
      (PrimeKernelSpec.poleTerm (fun x => (Φ x : ℂ)) ξ P v).re -
        (primeKernel Φ ξ P v).re ≤ P / 32 := by
    have h₁ := hest r ξ P v hP₂
    rw [primeSum_eq hΦ ξ hp] at h₁
    have h₂ := Complex.abs_re_le_norm
      (primeKernel Φ ξ P v - PrimeKernelSpec.poleTerm (fun x => (Φ x : ℂ)) ξ P v)
    rw [Complex.sub_re] at h₂
    rw [← neg_sub]
    have hheight := height_bound hQ hA hX hP₂ hlog hr hv
    have hpow : 0 ≤ P ^ (1 - WidthSpec.rho0 WidthSpec.delta) := by positivity
    have hb := add_le_add (mul_le_mul_of_nonneg_left hheight hpow)
      (le_refl (Real.sqrt P * Real.log (2 * P) ^ 2))
    exact (neg_le_abs _).trans ((h₂.trans h₁).trans
      ((mul_le_mul_of_nonneg_left hb hC).trans (herr P hP)))
  have hzero : |(0 : ℝ)| ≤ X ^ A := by simpa using (Real.rpow_nonneg (by linarith : 0 ≤ X) A)
  have hbase := he 1 (1 : DirichletCharacter ℂ 1) 0 (by simpa) hzero
  have htwist := he q χ w hq hw
  rw [pole_re hΦ _ hp, ite_eq_left rfl] at hbase
  rw [pole_re hΦ _ hp] at htwist
  simp only [zero_mul, Real.cos_zero, mul_one] at hbase
  rw [normalizedBlock_eq, le_div_iff₀ hp]
  have h₁ : IntegrableOn Φ (Icc (1 / 2 : ℝ) 3) :=
    hΦ.1.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have h₂ : IntegrableOn (fun x => Φ x * Real.cos (w * Real.log (P * x)))
      (Icc (1 / 2 : ℝ) 3) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply hΦ.1.continuous.continuousOn.mul
    apply Real.continuous_cos.comp_continuousOn
    apply continuousOn_const.mul
    exact Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id)
      (fun x hx => (mul_pos hp (by linarith [hx.1])).ne')
  by_cases hχ : χ = 1
  · simp only [hχ, ite_eq_left, poleDensity, one_mul] at htwist ⊢
    simp_rw [mul_add, mul_one]
    rw [integral_add h₁ h₂]
    linarith
  · simp only [hχ, ite_false, poleDensity, zero_mul, add_zero, mul_one] at htwist ⊢
    linarith

private noncomputable def band (P : ℝ) : Finset ℕ :=
  (primesUpTo (3 * P)).filter fun p => P / 2 < (p : ℝ)

private theorem band_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (band ((8 : ℝ) ^ i)) (band ((8 : ℝ) ^ j)) := by
  suffices h : ∀ {a b : ℕ}, a < b →
      Disjoint (band ((8 : ℝ) ^ a)) (band ((8 : ℝ) ^ b)) by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h hlt
    · exact (h hlt).symm
  intro a b hab
  rw [Finset.disjoint_left]
  intro p ha hb
  have hpow : (8 : ℝ) ^ (a + 1) ≤ 8 ^ b :=
    pow_le_pow_right₀ (by norm_num) hab
  rw [pow_succ] at hpow
  have hpa := ((mem_primesUpTo _ _).mp (Finset.mem_filter.mp ha).1).2
  have hpb := (Finset.mem_filter.mp hb).2
  linarith [show 0 < (8 : ℝ) ^ a by positivity]

private theorem block_le_band {Φ : ℝ → ℝ} (hΦ : IsPrimeMajorant Φ)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, Φ x ≤ M)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ 2 * k) (w : ℝ) :
    normalizedBlock Φ χ ((8 : ℝ) ^ i) w / (k : ℝ) ≤
      (9 * M * Real.log 8) *
        ∑ p ∈ band ((8 : ℝ) ^ i), primeNumerator χ w p / (p : ℝ) := by
  let P : ℝ := 8 ^ i
  have hP : 0 < P := by dsimp [P]; positivity
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hlog : Real.log (3 * P) ≤ 3 * (k : ℝ) * Real.log 8 := by
    rw [Real.log_mul (by norm_num) hP.ne']
    simp only [P, Real.log_pow]
    have h₁ := Real.log_le_log (by norm_num : 0 < (3 : ℝ)) (show (3 : ℝ) ≤ 8 by norm_num)
    have hi' : (i : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hi
    have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  unfold normalizedBlock
  change (∑ p ∈ primesUpTo (3 * P), Φ ((p : ℝ) / P) * Real.log p *
    primeNumerator χ w p) / P / (k : ℝ) ≤ _
  rw [← Finset.sum_filter_of_ne (p := fun p : ℕ => P / 2 < (p : ℝ))]
  · rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := (mem_primesUpTo _ _).mp (Finset.mem_filter.mp hp).1
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hprime.1.pos
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.1.one_le)
    have hpP : (p : ℝ) / P ≤ 3 := (div_le_iff₀ hP).mpr (by linarith [hprime.2])
    have hv := numerator_nonneg χ w p
    calc
      _ = (Φ ((p : ℝ) / P) * (Real.log p / k) * ((p : ℝ) / P)) *
          (primeNumerator χ w p / p) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hv hp₀.le)
        have hl : Real.log (p : ℝ) / k ≤ 3 * Real.log 8 :=
          (div_le_iff₀ hK).mpr (by
            have := (Real.log_le_log hp₀ hprime.2).trans hlog
            linarith)
        calc
          _ ≤ M * (3 * Real.log 8) * 3 := by
            gcongr
            exact hbound _
          _ = _ := by ring
  · intro p _ hp
    by_contra! hx
    apply hp
    have hz := majorant_zero hΦ (x := (p : ℝ) / P) (fun h => by
      have hh := (lt_div_iff₀ hP).mp h.1
      linarith)
    simp [hz]

private theorem band_total_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w X : ℝ) (m : ℕ) (hm : 0 < m) (s : Finset ℕ) (f : ℕ → ℕ) (hf : Function.Injective f)
    (hP : ∀ k ∈ s, 3 * (8 : ℝ) ^ f k ≤ X)
    (hmP : ∀ k ∈ s, (m : ℝ) ≤ (8 : ℝ) ^ f k / 2) :
    (∑ k ∈ s, ∑ p ∈ band ((8 : ℝ) ^ f k), primeNumerator χ w p / (p : ℝ)) ≤
      ∑ p ∈ (primesUpTo X).filter (fun p => ¬ p ∣ m), primeNumerator χ w p / (p : ℝ) := by
  classical
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨k, hk, hk'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hk'', hlt⟩ := Finset.mem_filter.mp hk'
      obtain ⟨hp', hle⟩ := (mem_primesUpTo _ _).mp hk''
      refine Finset.mem_filter.mpr ⟨(mem_primesUpTo _ _).mpr ⟨hp', hle.trans (hP k hk)⟩, ?_⟩
      intro h
      have h' : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm h
      linarith [hmP k hk]
    · intro p _ _
      exact div_nonneg (numerator_nonneg χ w p) (Nat.cast_nonneg _)
  · intro i hi j hj hij
    exact band_disjoint (fun h => hij (hf h))

private theorem reciprocal_indices {n : ℕ} (hn : 0 < n) (J : ℕ) :
    (J : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico n (2 ^ J * n), 1 / (k : ℝ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    let a := (2 : ℕ) ^ J * n
    have ha : 0 < a := by dsimp [a]; positivity
    have hna : n ≤ a := by
      simpa using Nat.mul_le_mul_right n (Nat.one_le_pow J 2 (by decide))
    have h₂ : (2 : ℕ) ^ (J + 1) * n = 2 * a := by dsimp [a]; rw [pow_succ]; ring
    rw [h₂, ← Finset.sum_Ico_consecutive _ hna (by omega : a ≤ 2 * a)]
    have htail : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico a (2 * a), 1 / (k : ℝ) := by
      calc
        _ = ∑ _k ∈ Finset.Ico a (2 * a), (1 / (2 * (a : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          rw [show 2 * a - a = a by omega]
          have h : 0 < (a : ℝ) := by exact_mod_cast ha
          field_simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro k hk
          apply one_div_le_one_div_of_le
          · exact_mod_cast ha.trans_le (Finset.mem_Ico.mp hk).1
          · exact_mod_cast (Finset.mem_Ico.mp hk).2.le
    push_cast
    linarith

theorem plusSign : PlusSignSpec.plusSignStatement := by
  classical
  intro Q A hQ hA m hm B
  obtain ⟨Φ, hΦ⟩ := SufficientEstimates.primeMajorantExists
  obtain ⟨M₀, hM₀, hbound⟩ := majorantBound hΦ
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hMbound x : Φ x ≤ M := (hbound x).trans (le_max_right _ _)
  let K := 9 * M * Real.log 8
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (32 * K * B)
  let D : ℕ := 4 * 2 ^ J
  have hD : 0 < D := by dsimp [D]; positivity
  have hD₀ : 0 < (D : ℝ) := by exact_mod_cast hD
  obtain ⟨P₀, hP₀, hestimate⟩ := normalized_estimate hΦ hQ hA
    (L := 2 * (D : ℝ)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1 : ℝ) < 8 by norm_num)).eventually_ge_atTop (max P₀ (2 * (m : ℝ))))
  let N₀ := max 1 N
  let X₀ : ℝ := 8 ^ (D * N₀)
  have hNpos : 0 < N₀ := zero_lt_one.trans_le (le_max_left _ _)
  have hX₀ : 2 ≤ X₀ := by
    have hh : (8 : ℝ) ^ (1 : ℕ) ≤ X₀ :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (mul_pos hD hNpos))
    norm_num at hh
    linarith
  refine ⟨X₀, hX₀, fun X hX q _ hq χ w hw => ?_⟩
  have hX₂ := hX₀.trans hX
  have hXpos : 0 < X := by linarith
  let n := ⌊Real.log X / ((D : ℝ) * Real.log 8)⌋₊
  have hden : 0 < (D : ℝ) * Real.log 8 := by positivity
  have hln : 0 ≤ Real.log X / ((D : ℝ) * Real.log 8) :=
    div_nonneg (Real.log_nonneg (by linarith)) hden.le
  have hle : (n : ℝ) ≤ Real.log X / ((D : ℝ) * Real.log 8) := Nat.floor_le hln
  have hlt : Real.log X / ((D : ℝ) * Real.log 8) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn₀ : N₀ ≤ n := by
    apply Nat.le_floor
    apply (le_div_iff₀ hden).mpr
    have he := Real.log_le_log (by dsimp [X₀]; positivity) hX
    rw [show Real.log X₀ = (D : ℝ) * N₀ * Real.log 8 by
      simp [X₀, Real.log_pow, Nat.cast_mul]] at he
    linarith
  have hn : 0 < n := hNpos.trans_le hn₀
  let s := Finset.Ico n (2 ^ J * n)
  have hbounds (k : ℕ) (hk : k ∈ s) (i : ℕ) (hi₁ : k ≤ i) (hi₂ : i ≤ 2 * k) :
      P₀ ≤ (8 : ℝ) ^ i ∧ (m : ℝ) ≤ (8 : ℝ) ^ i / 2 ∧
      3 * (8 : ℝ) ^ i ≤ X ∧ Real.log X ≤ (2 * (D : ℝ)) * Real.log ((8 : ℝ) ^ i) := by
    have hk' := Finset.mem_Ico.mp hk
    have hh := hN i ((le_max_right 1 N).trans (hn₀.trans (hk'.1.trans hi₁)))
    refine ⟨(le_max_left _ _).trans hh, by linarith [(le_max_right P₀ (2 * (m : ℝ))).trans hh],
      ?_, ?_⟩
    · have hidx : i + 1 ≤ D * n := by
        have he : D * n = 4 * (2 ^ J * n) := by simp [D, Nat.mul_assoc]
        omega
      have hpow : (8 : ℝ) ^ (D * n) ≤ X := by
        apply (Real.log_le_log_iff (by positivity) hXpos).mp
        rw [Real.log_pow, Nat.cast_mul]
        have := (le_div_iff₀ hden).mp hle
        linarith
      calc
        _ ≤ (8 : ℝ) ^ (i + 1) := by rw [pow_succ]; nlinarith [show 0 < (8 : ℝ)^i by positivity]
        _ ≤ (8 : ℝ) ^ (D * n) := pow_le_pow_right₀ (by norm_num) hidx
        _ ≤ _ := hpow
    · rw [Real.log_pow]
      have hni : n ≤ i := hk'.1.trans hi₁
      have hnn : 1 ≤ n := hn
      have h : (n : ℝ) + 1 ≤ 2 * (i : ℝ) := by exact_mod_cast (show n + 1 ≤ 2 * i by omega)
      have h' := mul_le_mul_of_nonneg_right h hden.le
      have h'' := (div_lt_iff₀ hden).mp hlt
      linarith
  have hpair (k : ℕ) (hk : k ∈ s) :
      (1 / 8 : ℝ) ≤ normalizedBlock Φ χ (8 ^ k) w + normalizedBlock Φ χ (8 ^ (2 * k)) w := by
    obtain ⟨hk₀, _, _, hklog⟩ := hbounds k hk k le_rfl (by omega)
    obtain ⟨hk₂, _, _, hklog₂⟩ := hbounds k hk (2 * k) (by omega) le_rfl
    have h₁ := hestimate X (8 ^ k) (by linarith) hk₀ hklog q χ w hq hw
    have h₂ := hestimate X (8 ^ (2 * k)) (by linarith) hk₂ hklog₂ q χ w hq hw
    have hd : (if χ = 1 then (1 : ℝ) else 0) = 0 ∨ (if χ = 1 then (1 : ℝ) else 0) = 1 := by
      split_ifs <;> simp
    have h := paired_density hΦ (P := (8 : ℝ) ^ k) (w := w) hd (by positivity)
    rw [← pow_mul, Nat.mul_comm k 2] at h
    linarith
  let T := ∑ p ∈ (primesUpTo X).filter (fun p => ¬ p ∣ m), primeNumerator χ w p / (p : ℝ)
  have hsum : (∑ k ∈ s, (1 / (k : ℝ)) / 8) ≤ 2 * K * T := by
    calc
      _ ≤ ∑ k ∈ s, (normalizedBlock Φ χ (8 ^ k) w +
          normalizedBlock Φ χ (8 ^ (2 * k)) w) / (k : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [show (1 / (k : ℝ)) / 8 = (1 / 8) / (k : ℝ) by ring]
        exact div_le_div_of_nonneg_right (hpair k hk) (Nat.cast_nonneg _)
      _ ≤ (K * ∑ k ∈ s, ∑ p ∈ band ((8 : ℝ) ^ k), primeNumerator χ w p / (p : ℝ)) +
          (K * ∑ k ∈ s, ∑ p ∈ band ((8 : ℝ) ^ (2 * k)), primeNumerator χ w p / (p : ℝ)) := by
        rw [Finset.mul_sum s, Finset.mul_sum s, ← Finset.sum_add_distrib]
        simp only [add_div]
        apply Finset.sum_le_sum
        intro k hk
        have hk' : 1 ≤ k := hn.trans_le (Finset.mem_Ico.mp hk).1
        exact add_le_add (block_le_band hΦ hM.le hMbound χ (i := k) hk' (by omega) w)
          (block_le_band hΦ hM.le hMbound χ hk' le_rfl w)
      _ ≤ _ := by
        have h₁ := band_total_le χ w X m hm s id (fun _ _ h => h)
          (fun k hk => (hbounds k hk k le_rfl (by omega)).2.2.1)
          (fun k hk => (hbounds k hk k le_rfl (by omega)).2.1)
        have h₂ := band_total_le χ w X m hm s (fun k => 2 * k) (by intro i j h; change 2 * i = 2 * j at h; omega)
          (fun k hk => (hbounds k hk (2 * k) (by omega) le_rfl).2.2.1)
          (fun k hk => (hbounds k hk (2 * k) (by omega) le_rfl).2.1)
        simp only [id_eq] at h₁
        change _ ≤ T at h₁ h₂
        nlinarith [mul_le_mul_of_nonneg_left h₁ hK.le, mul_le_mul_of_nonneg_left h₂ hK.le]
  rw [← Finset.sum_div] at hsum
  have hJsum := reciprocal_indices hn J
  change (J : ℝ) / 2 ≤ ∑ k ∈ s, 1 / (k : ℝ) at hJsum
  change B ≤ T
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left h hK]

end LocalUniformity.PlusSign
