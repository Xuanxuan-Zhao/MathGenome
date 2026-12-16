import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Negative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativePrimes

open Filter Finset
open OrdinaryV89

namespace ShiftLimits.Classical

-- The v89 proof uses the squared-series lower bound and the escaping-frequency
-- estimate, then treats the bounded-frequency case using real characters.
theorem negativePrimes : NegativeSpec.negativePrimesStatement := OrdinaryV89.negativePrimes

theorem negativePrimesD : NegativeSpec.negativePrimesDStatement := by
  intro b hb
  exact negativePrimes b hb 1 zero_lt_one

theorem moebius_dAtHeight : NegativeSpec.moebiusStatement := OrdinaryV89.moebius_dAtHeight

theorem liouville_dAtHeight : NegativeSpec.liouvilleStatement := OrdinaryV89.liouville_dAtHeight

private theorem isQuadratic_of_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : ∀ a : ZMod q, (χ a).im = 0) : χ.IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hnorm := χ.unit_norm_eq_one u
    have hcast : (↑(χ (u : ZMod q)).re : ℂ) = χ (u : ZMod q) :=
      Complex.ext (by simp) (by simp [hχ])
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm
    rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp hnorm with hp | hn
    · exact Or.inr (Or.inl (by rw [← hcast, hp]; norm_num))
    · exact Or.inr (Or.inr (by rw [← hcast, hn]; norm_num))
  · exact Or.inl (χ.map_nonunit ha)

theorem harmonicConverges : NegativeSpec.harmonicConvergesStatement := by
  intro q _ χ hreal hnonprincipal
  have h := (PositiveConvolution.harmonicConverges χ
    (isQuadratic_of_real χ hreal) hnonprincipal).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun N : ℕ => ∑ n ∈ range (N + 1),
    (characterSequence χ n).re / (n : ℝ)) atTop _ at h
  simpa only [sum_range_succ', Nat.cast_zero, div_zero, add_zero] using h

theorem harmonicPositive : NegativeSpec.harmonicPositiveStatement := by
  intro q _ χ hreal hnonprincipal
  exact PositiveConvolution.harmonicPositive χ (isQuadratic_of_real χ hreal) hnonprincipal

theorem primeReciprocalDiverges : NegativeSpec.primeReciprocalDivergesStatement := by
  intro q _ χ hreal hnonprincipal
  exact PositiveConvolution.primeReciprocalDiverges χ (isQuadratic_of_real χ hreal) hnonprincipal

theorem divisorSumBound : NegativeSpec.divisorSumBoundStatement := by
  intro q _ χ hreal
  exact PositiveConvolution.divisorSumBound χ (isQuadratic_of_real χ hreal)

private theorem smoothedSum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {W : ℝ → ℝ} (hW : Function.support W ⊆ Set.Ioo (1 / 2 : ℝ) 3) {Y : ℝ} (hY : 0 < Y) :
    (∑' n : ℕ, PositiveConvolution.divisorSum χ n * W ((n : ℝ) / Y)) =
      PositiveConvolution.weightedSum χ W Y := by
  unfold PositiveConvolution.weightedSum PositiveConvolutionSpec.weightedSum
  refine tsum_eq_sum (s := range (⌊3 * Y⌋₊ + 1)) (fun n hn => ?_)
  have hn' : ⌊3 * Y⌋₊ < n := by simpa [mem_range, Nat.lt_succ_iff] using hn
  have hlarge : 3 < (n : ℝ) / Y := by
    rw [lt_div_iff₀ hY]
    exact Nat.lt_of_floor_lt hn'
  have hzero : W ((n : ℝ) / Y) = 0 := by
    by_contra h
    exact hlarge.not_ge (hW (Function.mem_support.mpr h)).2.le
  simp [hzero]

theorem smoothedAsymptotic : NegativeSpec.smoothedAsymptoticStatement := by
  intro q _ W hsmooth hsupport hnonneg hone
  obtain ⟨c, hc, hlower⟩ :=
    PositiveConvolution.weightedLowerBound (q := q) W hsmooth hsupport hnonneg hone
  obtain ⟨C, hC, herror⟩ :=
    PositiveConvolution.weightedEstimate (q := q) W hsmooth hsupport hnonneg hone
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlower, herror] with Y hY hlow herr
  intro χ hreal hnonprincipal
  dsimp only
  rw [smoothedSum_eq χ hsupport hY]
  exact ⟨hlow χ (isQuadratic_of_real χ hreal) hnonprincipal,
    herr χ (isQuadratic_of_real χ hreal) hnonprincipal⟩

end ShiftLimits.Classical
