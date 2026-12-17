import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ESmallComparison
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.SmallPrimeComparison

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.ESmallComparison

open ShiftLimits SmallPrimeModel SmallPrimeIndependence

private theorem inv_le_comparisonError (r : ℕ) (X : ℝ) (hX : 0 < X) :
    1 / X ≤ comparisonError r X := by
  let R := cutoff X
  let D := ⌊Real.sqrt (Real.log X / Real.log R)⌋₊
  have hR : 1 ≤ R := Real.one_le_exp (sq_nonneg _)
  have hD : 1 ≤ (D : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg D)
  have htwo : 1 ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
  have hpow : 1 ≤ R ^ (2 * D) := one_le_pow₀ hR
  have hnum : 1 ≤ ((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) := by
    simpa only [one_mul] using
      mul_le_mul (mul_le_mul hD htwo zero_le_one (by positivity)) hpow
        zero_le_one (by positivity)
  have htrunc : 0 ≤ (r : ℝ) * (∑ p ∈ LocalUniformity.primesUpTo R,
      (((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹)) := by positivity
  have htail : 0 ≤ (2 * r * (∑ p ∈ LocalUniformity.primesUpTo R, (p : ℝ)⁻¹)) ^ D /
      (D.factorial : ℝ) := by positivity
  have hcrt := div_le_div_of_nonneg_right hnum hX.le
  unfold comparisonError
  change 1 / X ≤ _ + ((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) / X + _
  linarith only [hcrt, htrunc, htail]

private theorem norm_shifted_product_le_one {r : ℕ} (b : Fin r → ℤ)
    (w : Fin r → Phase) (n : ℕ) :
    ‖∏ i, (w i).zeroExtend ((n : ℤ) + b i)‖ ≤ 1 := by
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
  intro i _
  by_cases h : 0 < (n : ℤ) + b i
  · simp [Phase.zeroExtend_of_pos _ h]
  · simp [Phase.zeroExtend_of_nonpos _ (le_of_not_gt h)]

theorem comparisonBound : ESmallComparisonSpec.comparisonBoundStatement := by
  intro r b hb
  obtain ⟨C, X₀, hC, hX₀, hbound⟩ :=
    ComplexShiftLimits.Companion.SmallPrimeComparison.comparisonBound r b hb
  refine ⟨C + 1, X₀, by positivity, hX₀, ?_⟩
  intro X hX w hw
  have hXone : 1 ≤ X := hX₀.le.trans hX
  let f : ℕ → ℂ := fun n ↦ ∏ i, (w i).zeroExtend ((n : ℤ) + b i)
  have hnormalize :=
    ComplexShiftLimits.Companion.SmallPrimeComparison.normalizationBound X hXone f
      (norm_shifted_product_le_one b w)
  change ‖dyadicMean X f - modelMean (cutoff X) b w‖ ≤ _
  calc
    _ ≤ ‖dyadicMean X f - intervalMean X f‖ +
          ‖intervalMean X f - modelMean (cutoff X) b w‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ comparisonError r X + C * comparisonError r X := by
      rw [norm_sub_rev (dyadicMean X f) (intervalMean X f)]
      exact add_le_add
        (hnormalize.trans (inv_le_comparisonError r X (zero_lt_one.trans_le hXone)))
        (hbound X hX w hw)
    _ = (C + 1) * comparisonError r X := by ring

theorem error_tendsto_zero : ESmallComparisonSpec.errorTendsToZeroStatement :=
  ComplexShiftLimits.Companion.SmallPrimeComparison.error_tendsto_zero

theorem comparison : ESmallComparisonSpec.comparisonStatement := by
  intro r b X w hb hX hw
  obtain ⟨C, X₀, _, _, hbound⟩ := comparisonBound r b hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun k ↦ C * comparisonError r (X k)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((error_tendsto_zero r).comp hX).const_mul C
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _))
    ((hX.eventually_ge_atTop X₀).mono (fun k hk ↦
      hbound (X k) hk (w k) (hw k))) hlim

theorem marginalComparison : ESmallComparisonSpec.marginalComparisonStatement := by
  intro r b X w hX hw i
  simpa only [Fin.prod_univ_one] using
    comparison 1 (fun _ ↦ b i) X (fun k _ ↦ w k i)
      (fun _ _ _ ↦ Subsingleton.elim _ _) hX (fun k _ ↦ hw k i)

theorem localBound : ESmallComparisonSpec.localBoundStatement :=
  ComplexShiftLimits.Companion.SmallPrimeComparison.localBound

theorem fixedPrime : ESmallComparisonSpec.fixedPrimeStatement :=
  ComplexShiftLimits.Companion.SmallPrimeComparison.fixedPrime

theorem independence : ESmallComparisonSpec.independenceStatement :=
  ComplexShiftLimits.Companion.SmallPrimeComparison.independence

theorem independence_atTop : ESmallComparisonSpec.independenceAtTopStatement :=
  ComplexShiftLimits.Companion.SmallPrimeComparison.independence_atTop

end ArithmeticShiftLaws.ESmallComparison
