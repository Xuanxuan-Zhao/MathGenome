import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticLargeInverseCoefficient
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTruncation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPolynomial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticEulerLog
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPeriodic
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.SexticLargeInverseCoefficient

open SexticSeriesSpec SexticTruncationSpec SexticInverseSeriesSpec
open PowerSeries (coeff constantCoeff trunc logOf)
open Filter
open scoped Topology

open private norm_nonneg norm_trunc_le norm_change_radius norm_C_mul radius_ge_one
  radius_sq_lt from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTruncation
open private series_at_center from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticEulerLog

/-- The normalized truncation has a bound with a constant independent of the pair. -/
private theorem testPolynomialNorm :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ),
        ψ.IsPrimitive → ¬ sexticExceptional ψ v → ∀ N : ℕ,
        coeffNorm sexticRadius (testPolynomial ψ v N : PowerSeries ℂ) ≤
          C * sexticHeight ψ v := by
  obtain ⟨K, hK, hperiodic⟩ := SexticPeriodic.nonexceptionalCoeffNorm
  let L : ℝ := 1 + |∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2|
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L * K, mul_pos hL hK, ?_⟩
  intro q _ ψ v hψ hv N
  let A := characterSeries ψ v
  obtain ⟨hA, _, hsum⟩ := hperiodic ψ v hψ hv
  have hr : 0 < sexticRadius := zero_lt_one.trans_le radius_ge_one
  have hrt : sexticRadius ≤ (3 / 2 : ℝ) :=
    (le_self_pow₀ radius_ge_one (by decide : 2 ≠ 0)).trans radius_sq_lt.le
  obtain ⟨hAr, hAr_le⟩ := norm_change_radius hr hrt hA
  have hA_bound : coeffNorm sexticRadius A ≤ K * sexticHeight ψ v :=
    hAr_le.trans ((le_add_of_nonneg_right (norm_nonneg _ (by norm_num) _)).trans hsum)
  have hInv : ‖(constantCoeff A)⁻¹‖ ≤ L := by
    obtain ⟨_, h⟩ := SexticEulerLog.centerBound ψ v
    rw [series_at_center] at h
    exact h.trans ((le_abs_self _).trans (by dsimp [L]; linarith))
  simp only [testPolynomial, Polynomial.coe_mul, Polynomial.coe_C, norm_C_mul]
  calc
    _ ≤ ‖(constantCoeff A)⁻¹‖ * coeffNorm sexticRadius A :=
      mul_le_mul_of_nonneg_left (norm_trunc_le hAr _) (_root_.norm_nonneg _)
    _ ≤ L * (K * sexticHeight ψ v) :=
      mul_le_mul hInv hA_bound (norm_nonneg _ hr.le _) hL.le
    _ = (L * K) * sexticHeight ψ v := (mul_assoc ..).symm

/-- The coefficient of a normalized formal logarithm through degree `m`
depends only on its input through degree `m`. -/
private theorem logOf_coeff_eq_of_trunc_eq {A B : PowerSeries ℂ} {m : ℕ}
    (hA : constantCoeff A = 1) (hB : constantCoeff B = 1)
    (h : trunc (m + 1) A = trunc (m + 1) B) :
    coeff m (logOf A) = coeff m (logOf B) := by
  have hSA : PowerSeries.HasSubst (A - 1) :=
    .of_constantCoeff_zero' (by simp [hA])
  have hSB : PowerSeries.HasSubst (B - 1) :=
    .of_constantCoeff_zero' (by simp [hB])
  have hsub : trunc (m + 1) (A - 1) = trunc (m + 1) (B - 1) := by
    rw [PowerSeries.trunc_sub, PowerSeries.trunc_sub, h]
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq, PowerSeries.coeff_subst' hSA,
    PowerSeries.coeff_subst' hSB]
  apply finsum_congr
  intro j
  congr 1
  rw [← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self m) (f := (A - 1) ^ j),
    ← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self m) (f := (B - 1) ^ j),
    ← PowerSeries.trunc_trunc_pow (A - 1), hsub, PowerSeries.trunc_trunc_pow]

private theorem testPolynomialLogCoeff {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ 2 * N)
    (hP : constantCoeff (testPolynomial ψ v N : PowerSeries ℂ) = 1) :
    coeff m (formalLog (testPolynomial ψ v N : PowerSeries ℂ) hP) =
      sexticCoefficient ψ v m := by
  obtain ⟨hA, _, hCoeff⟩ := SexticEulerLog.formalCoefficients ψ v
  change coeff m (logOf (testPolynomial ψ v N : PowerSeries ℂ)) = _
  rw [← hCoeff m hm]
  apply logOf_coeff_eq_of_trunc_eq hP hA
  simp only [testPolynomial, truncLe, Polynomial.coe_mul, Polynomial.coe_C,
    SexticEulerLogSpec.normalizedCharacterSeries, PowerSeries.trunc_C_mul]
  rw [PowerSeries.trunc_trunc_of_le _ (Nat.succ_le_succ hmN)]

private theorem height_ge_one {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    1 ≤ sexticHeight ψ v := by
  have hc : (1 : ℝ) ≤ (ψ.conductor : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr ψ.conductor_ne_zero
  unfold sexticHeight
  nlinarith [mul_nonneg (show 0 ≤ (ψ.conductor : ℝ) by positivity) (abs_nonneg v)]

theorem largeInverseCoefficient :
    SexticLargeInverseCoefficientSpec.largeInverseCoefficientStatement := by
  obtain ⟨C, hC, hNorm⟩ := testPolynomialNorm
  have hExp : Tendsto (fun m : ℕ => Real.exp ((4 / 10 ^ 7 : ℝ) * m)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hExp.eventually_ge_atTop (2 * (C + 1)))
  refine ⟨max 1 m₀, le_max_left .., ?_⟩
  intro m hm q _ ψ v hψ hv hHeight hLarge
  have hm₁ : 1 ≤ m := (le_max_left ..).trans hm
  have hmExp : 2 * (C + 1) ≤ Real.exp ((4 / 10 ^ 7 : ℝ) * m) :=
    hm₀ m ((le_max_right ..).trans hm)
  obtain ⟨K, _, hError⟩ := SexticTruncation.errorEstimate ψ v hψ hv
  have hTendsto : Tendsto (fun N => K * errorBound N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := K)).mul
        (show Tendsto errorBound atTop (𝓝 0) from SexticTruncation.errorBoundTendsto)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hTendsto.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max m n₀, ?_⟩
  intro N hN
  have hmN : m ≤ N := (le_max_left ..).trans hN
  have hN₁ : 1 ≤ N := hm₁.trans hmN
  by_contra h
  have hSmall : ∀ k : ℕ, N ≤ k → k ≤ 2 * N →
      ‖mobiusCoefficient ψ v k‖ ≤ Real.exp (-(4 / 10 ^ 6 : ℝ) * N) := by
    intro k hk hk'
    exact le_of_not_gt (fun hLargeK => h ⟨k, hk, hk', hLargeK⟩)
  let P := testPolynomial ψ v N
  let Q := inversePolynomial ψ v N
  obtain ⟨hp, hq⟩ := SexticTruncation.constantTerms ψ v N hN₁
  have hP : constantCoeff (P : PowerSeries ℂ) = 1 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] using hp
  have hQ : constantCoeff (Q : PowerSeries ℂ) = 1 := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] using hq
  have hr : 0 < sexticRadius := zero_lt_one.trans_le radius_ge_one
  have he : coeffNorm sexticRadius ((1 - P * Q : Polynomial ℂ) : PowerSeries ℂ) < 1 :=
    (hError N hN₁ hSmall).trans_lt (hn₀ N ((le_max_right ..).trans hN))
  obtain ⟨_, htest⟩ := SexticPolynomial.polynomialTest sexticRadius hr P Q hP hQ he
  have hB := htest m hm₁
  rw [testPolynomialLogCoeff ψ v hm₁ (by omega) hP] at hB
  have hNorm_pos : 0 < coeffNorm sexticRadius (P : PowerSeries ℂ) := by
    have hsum := (OrdinaryV89.SexticSeries.hasFiniteCoeffNorm_polynomial hr P).2
    have hzero := hsum.le_tsum 0 (fun j _ => mul_nonneg (_root_.norm_nonneg _) (pow_nonneg hr.le j))
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hP, norm_one, pow_zero,
      mul_one] at hzero
    exact zero_lt_one.trans_le hzero
  have hH : 0 < sexticHeight ψ v := zero_lt_one.trans_le (height_ge_one ψ v)
  have hLog : Real.log (coeffNorm sexticRadius (P : PowerSeries ℂ)) ≤
      (C + 1) * Real.exp ((1 / 10 ^ 7 : ℝ) * m) := by
    calc
      _ ≤ Real.log (C * sexticHeight ψ v) := Real.log_le_log hNorm_pos (hNorm ψ v hψ hv N)
      _ = Real.log C + Real.log (sexticHeight ψ v) := Real.log_mul hC.ne' hH.ne'
      _ ≤ C + Real.exp ((1 / 10 ^ 7 : ℝ) * m) := by
        have := Real.log_le_sub_one_of_pos hC
        linarith
      _ ≤ _ := by
        have hOne := Real.one_le_exp (by positivity : 0 ≤ (1 / 10 ^ 7 : ℝ) * m)
        nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hOne)]
  have hPow : sexticRadius ^ m * Real.exp (-(5 / 10 ^ 7 : ℝ) * m) =
      Real.exp ((4 / 10 ^ 7 : ℝ) * m) * Real.exp ((1 / 10 ^ 7 : ℝ) * m) := by
    rw [sexticRadius, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hcontr : sexticRadius ^ m * Real.exp (-(5 / 10 ^ 7 : ℝ) * m) <
      sexticRadius ^ m * Real.exp (-(5 / 10 ^ 7 : ℝ) * m) :=
    calc
      sexticRadius ^ m * Real.exp (-(5 / 10 ^ 7 : ℝ) * m) <
          sexticRadius ^ m * ‖sexticCoefficient ψ v m‖ :=
        mul_lt_mul_of_pos_left hLarge (pow_pos hr m)
      _ ≤ 2 * Real.log (coeffNorm sexticRadius (P : PowerSeries ℂ)) := hB
      _ ≤ 2 * ((C + 1) * Real.exp ((1 / 10 ^ 7 : ℝ) * m)) := by gcongr
      _ ≤ sexticRadius ^ m * Real.exp (-(5 / 10 ^ 7 : ℝ) * m) := by
        rw [hPow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmExp (Real.exp_pos _).le
  exact (lt_irrefl _ hcontr)

end OrdinaryV89.SexticLargeInverseCoefficient
