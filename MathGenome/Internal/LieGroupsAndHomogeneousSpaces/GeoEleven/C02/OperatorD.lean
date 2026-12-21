import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.OperatorD
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open scoped ENNReal Interval Nat
open MeasureTheory

namespace GeoEleven.C02

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operator series for the left-trivialized differential of the exponential. -/
noncomputable def operatorD (A : E →L[ℝ] E) : E →L[ℝ] E :=
  Specs.GeoEleven.C02.OperatorD.value A

private theorem inv_factorial_succ_le (n : ℕ) :
    ((↑((n + 1)!) : ℝ)⁻¹) ≤ ((↑(n !) : ℝ)⁻¹) := by
  apply inv_anti₀ (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_succ n)

private theorem endomorphism_norm_pow_le (A : E →L[ℝ] E) (n : ℕ) :
    ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  cases n with
  | zero => rw [pow_zero, pow_zero]
            exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)
  | succ n => exact norm_pow_le' A (Nat.succ_pos n)

private theorem norm_operatorD_term_le (A : E →L[ℝ] E) (n : ℕ) {R : ℝ}
    (hA : ‖A‖ ≤ R) :
    ‖((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n‖ ≤ R ^ n / n ! := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  have hpow : ‖(-A) ^ n‖ ≤ R ^ n := by
    refine (endomorphism_norm_pow_le (-A) n).trans ?_
    rw [norm_neg]
    gcongr
  exact mul_le_mul (inv_factorial_succ_le n) hpow (norm_nonneg _) (by positivity)

theorem operatorD_absolute (A : E →L[ℝ] E) :
    Summable fun n : ℕ => ‖((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n‖ :=
  (Real.summable_pow_div_factorial ‖A‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => norm_operatorD_term_le A n le_rfl)

theorem operatorD_uniform [CompleteSpace E] (R : ℝ) :
    HasSumUniformlyOn
      (fun (n : ℕ) (A : E →L[ℝ] E) => ((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n)
      operatorD (Metric.closedBall 0 R) :=
  HasSumUniformlyOn.of_norm_le_summable (Real.summable_pow_div_factorial R)
    (fun n A hA => norm_operatorD_term_le A n (by simpa [Metric.mem_closedBall] using hA))

private theorem operatorDSeries_radius :
    (Specs.GeoEleven.C02.OperatorD.series E).radius = ∞ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  refine (Real.summable_pow_div_factorial (r : ℝ)).of_nonneg_of_le
    (fun n => by positivity) (fun n => ?_)
  have hmul : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n (E →L[ℝ] E)‖ ≤ 1 := by
    cases n with
    | zero =>
      rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ n => exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le
  rw [Specs.GeoEleven.C02.OperatorD.series, FormalMultilinearSeries.ofScalars_norm_eq_mul,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity) hmul).trans (inv_factorial_succ_le n)) (by positivity)

private theorem operatorDSeries_apply (A : E →L[ℝ] E) (n : ℕ) :
    Specs.GeoEleven.C02.OperatorD.series E n (fun _ => A) =
      ((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n := by
  rw [Specs.GeoEleven.C02.OperatorD.series, FormalMultilinearSeries.ofScalars_apply_eq]
  rw [← neg_one_smul ℝ A, smul_pow, smul_smul, mul_comm]

theorem operatorD_entire [CompleteSpace E] :
    HasFPowerSeriesOnBall operatorD (Specs.GeoEleven.C02.OperatorD.series E) 0 ∞ := by
  refine ⟨operatorDSeries_radius.ge, WithTop.top_pos, fun {A} _ => ?_⟩
  simpa only [zero_add, operatorDSeries_apply, operatorD, Specs.GeoEleven.C02.OperatorD.value]
    using (operatorD_absolute A).of_norm.hasSum

private theorem hasSum_operatorD_apply [CompleteSpace E] (A : E →L[ℝ] E) (Y : E) :
    HasSum (fun n : ℕ => (((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n) Y) (operatorD A Y) := by
  have h : HasSum (fun n : ℕ => ((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n) (operatorD A) :=
    (operatorD_absolute A).of_norm.hasSum
  simpa only [ContinuousLinearMap.apply_apply] using (ContinuousLinearMap.apply ℝ E Y).hasSum h

theorem operatorD_apply_eq_integral [CompleteSpace E] (A : E →L[ℝ] E) (Y : E) :
    operatorD A Y = ∫ t in (0 : ℝ)..1, (NormedSpace.exp ((-t) • A)) Y := by
  let F (n : ℕ) (t : ℝ) : E := t ^ n • (((↑(n !) : ℝ)⁻¹) • ((-A) ^ n) Y)
  let bound (n : ℕ) : ℝ := (‖A‖ ^ n / n !) * ‖Y‖
  have hb : Summable bound := (Real.summable_pow_div_factorial ‖A‖).mul_right ‖Y‖
  have hcont (n : ℕ) : Continuous (F n) := by
    dsimp [F]
    fun_prop
  have hnorm (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ‖F n t‖ ≤ bound n := by
    have ht' : ‖t ^ n‖ ≤ 1 := by
      rw [norm_pow, Real.norm_of_nonneg ht.1.le]
      exact pow_le_one₀ ht.1.le ht.2
    have hpow : ‖(-A) ^ n‖ ≤ ‖A‖ ^ n := by
      simpa only [norm_neg] using endomorphism_norm_pow_le (-A) n
    have hinv : 0 ≤ (↑(n !) : ℝ)⁻¹ := by positivity
    dsimp [F, bound]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hinv, div_eq_inv_mul, mul_assoc]
    calc
      _ ≤ (↑(n !) : ℝ)⁻¹ * ‖((-A) ^ n) Y‖ :=
        mul_le_of_le_one_left (mul_nonneg hinv (norm_nonneg _)) ht'
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))) hinv
  have hsum (t : ℝ) : HasSum (fun n => F n t) ((NormedSpace.exp ((-t) • A)) Y) := by
    have h := (ContinuousLinearMap.apply ℝ E Y).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((-t) • A))
    have heq (n : ℕ) : (((↑(n !) : ℝ)⁻¹) • ((-t) • A) ^ n) Y = F n t := by
      rw [show (-t) • A = t • (-A) by simp, smul_pow]
      simp only [F, smul_apply, smul_smul]
      rw [mul_comm]
    simpa only [ContinuousLinearMap.apply_apply, heq] using h
  have hint : HasSum (fun n => ∫ t in (0 : ℝ)..1, F n t)
      (∫ t in (0 : ℝ)..1, (NormedSpace.exp ((-t) • A)) Y) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => bound n) (fun n => (hcont n).aestronglyMeasurable) ?_
      (ae_of_all _ fun _ _ => hb) intervalIntegrable_const (ae_of_all _ fun t _ => hsum t)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact fun n => ae_of_all _ fun t ht => hnorm n t ht
  have hterm (n : ℕ) :
      (∫ t in (0 : ℝ)..1, F n t) = (((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n) Y := by
    rw [show (F n) = fun t => t ^ n • (((↑(n !) : ℝ)⁻¹) • ((-A) ^ n) Y) from rfl,
      intervalIntegral.integral_smul_const, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div, smul_smul,
      smul_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev]
    rw [mul_comm]
  exact (hasSum_operatorD_apply A Y).unique (by simpa only [hterm] using hint)

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An intertwining map commutes with every term of the operator series. -/
theorem operatorD_intertwines [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →L[ℝ] E) (B : F →L[ℝ] F) (L : E →ₗ[ℝ] F)
    (h : ∀ Y, L (A Y) = B (L Y)) (Y : E) :
    L (operatorD A Y) = operatorD B (L Y) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hp (n : ℕ) (Z : E) : L (((-A) ^ n) Z) = ((-B) ^ n) (L Z) := by
    induction n generalizing Z with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change L (((-A) ^ n) ((-A) Z)) = ((-B) ^ n) ((-B) (L Z))
      rw [ih]
      simp only [neg_apply, map_neg, h]
  have hL := L.toContinuousLinearMap.hasSum (hasSum_operatorD_apply A Y)
  have hB := hasSum_operatorD_apply B (L Y)
  apply HasSum.unique hL
  simpa only [smul_apply, LinearMap.coe_toContinuousLinearMap',
    map_smul, hp] using hB

end GeoEleven.C02
