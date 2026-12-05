import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.WeightedKernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.DyadicKernels

/-! Weighted Plancherel implies the kernel bounds of AN06-D03-07. -/

open MeasureTheory

namespace AN06.Multipliers.Mihlin

open AN06.Fourier (Euclidean)
open P102.U3.Mihlin
  (KernelEstimates order_gt_half symbol_bound_nonneg integrable_of_weighted_memLp
    integral_norm_le_weighted_norm integral_norm_tail_le_weighted_norm
    kernelEstimates_mono kernelEstimates_hormander)

/-- Use Cauchy–Schwarz with the reciprocal weight, also on each tail. -/
private theorem kernelEstimates_for_cutoff {d : ℕ} (hd : 1 ≤ d)
    {χ : Euclidean d → ℝ} (hχ : IsCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A →
      KernelEstimates χ m A C := by
  obtain ⟨B, hB, hweighted⟩ := inverseKernel_weighted_bounds hd hχ
  let W := (eLpNorm (fun x : Euclidean d => ((1 + ‖x‖) ^ order d)⁻¹) 2 volume).toReal
  let T := (2 : ℝ) ^ order d * W
  let M := 1 + W + T
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := mul_nonneg (by positivity) hW
  have hM : 0 ≤ M := by dsimp only [M]; linarith
  have hM_one : 1 ≤ M := by dsimp only [M]; linarith
  have hM_weight : W ≤ M := by dsimp only [M]; linarith
  have hM_tail : T ≤ M := by dsimp only [M]; linarith
  refine ⟨M * B, mul_nonneg hM hB, ?_⟩
  intro m A hm j
  have hBA : 0 ≤ B * A := mul_nonneg hB (symbol_bound_nonneg hd hm)
  obtain ⟨hsmooth, hw, hgw, hsum⟩ := hweighted m A hm j
  let L := inverseKernel χ m j
  let wL := fun x => ((1 + ‖x‖) ^ order d : ℝ) • L x
  let wgL := fun x => ((1 + ‖x‖) ^ order d : ℝ) • gradient L x
  let l := (eLpNorm wL 2 volume).toReal
  let g := (eLpNorm wgL 2 volume).toReal
  have hsum' : l + g ≤ B * A := hsum
  have hl : l ≤ B * A := (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hsum'
  have hN : (d : ℝ) / 2 < order d := order_gt_half d
  have hbound {D : ℝ} (hD : D ≤ M) : D * (B * A) ≤ (M * B) * A := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hD hBA
  refine ⟨hsmooth, hw, hgw, ?_, integrable_of_weighted_memLp hN hw,
    integrable_of_weighted_memLp hN hgw, ?_, ?_⟩
  · exact hsum'.trans (by simpa only [one_mul] using hbound hM_one)
  · calc
      (∫ x, ‖L x‖) + (∫ x, ‖gradient L x‖)
          ≤ W * l + W * g :=
            add_le_add (integral_norm_le_weighted_norm hN hw)
              (integral_norm_le_weighted_norm hN hgw)
      _ = W * (l + g) := (mul_add _ _ _).symm
      _ ≤ W * (B * A) := mul_le_mul_of_nonneg_left hsum' hW
      _ ≤ (M * B) * A := hbound hM_weight
  · intro R hR
    have hRpos : 0 < R := zero_lt_one.trans_le hR
    refine (integral_norm_tail_le_weighted_norm hN hw hRpos).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hRpos.le _)
    change T * l ≤ (M * B) * A
    exact (mul_le_mul_of_nonneg_left hl hT).trans (hbound hM_tail)

/-- The block norms, tails, and finite-sum Hörmander bound for the given cutoff. -/
theorem dyadic_kernel_bounds {d : ℕ} (hd : 1 ≤ d)
    {χ : Euclidean d → ℝ} (hχ : IsCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A →
        (∀ j : ℤ,
          let L := inverseKernel χ m j
          Integrable L ∧ Integrable (gradient L) ∧
          (∫ x, ‖L x‖) + (∫ x, ‖gradient L x‖) ≤ C * A ∧
          ∀ R : ℝ, 1 ≤ R →
            (∫ x in {x | R < ‖x‖}, ‖L x‖) ≤
              C * A * R ^ (-((order d : ℝ) - (d : ℝ) / 2))) ∧
        (∀ (J : Finset ℤ) (h : Euclidean d), h ≠ 0 →
          let K := finiteKernel χ m J
          IntegrableOn (fun x => ‖K (x - h) - K x‖) {x | 2 * ‖h‖ < ‖x‖} ∧
          (∫ x in {x | 2 * ‖h‖ < ‖x‖}, ‖K (x - h) - K x‖) ≤ C * A) := by
  obtain ⟨B, hB, hblocks⟩ := kernelEstimates_for_cutoff hd hχ
  let H := ((d : ℝ) + 2) * B *
    (2 + (1 - (2 : ℝ) ^ (-((order d : ℝ) - (d : ℝ) / 2)))⁻¹)
  let C := max B H
  have hBC : B ≤ C := le_max_left _ _
  have hHC : H ≤ C := le_max_right _ _
  refine ⟨C, hB.trans hBC, ?_⟩
  intro m A hm
  have hA := symbol_bound_nonneg hd hm
  have hE := hblocks m A hm
  constructor
  · intro j
    obtain ⟨_, _, _, _, hL, hG, hnorm, htail⟩ := kernelEstimates_mono hA hBC hE j
    exact ⟨hL, hG, hnorm, htail⟩
  · intro J h hh
    obtain ⟨hi, hdiff⟩ := kernelEstimates_hormander hA hB hE J h hh
    exact ⟨hi, hdiff.trans (mul_le_mul_of_nonneg_right hHC hA)⟩

end AN06.Multipliers.Mihlin
