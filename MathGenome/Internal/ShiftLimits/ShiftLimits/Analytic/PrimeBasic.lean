import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.PrimeBasic
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCrt
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApFourier
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryPrimeEstimates
import Mathlib.Analysis.Complex.ExponentialBounds

namespace ShiftLimits.Analytic.PrimeBasic

open OrdinaryV89 PrimeBasicSpec Finset Real
open scoped BigOperators

universe u

theorem characterBasis : characterBasisStatement.{u} := ApFourier.jointEigenbasis

theorem cyclicCharacters : cyclicCharactersStatement := ApFourier.cyclicPhase

theorem unitCharacters : unitCharactersStatement :=
  ⟨ApFourier.dirichletOfUnit, ApFourier.dirichletOffUnits⟩

theorem coprimeCoordinates : coprimeCoordinatesStatement.{u} := ApCrt.coprimeCoordinates

theorem primePowerFactors : primePowerFactorsStatement := ApConductor.primePowerFactors

theorem conductorFromLocalExponents : conductorFromLocalExponentsStatement :=
  ApConductor.conductorFromLocalExponents

theorem primitiveInducing : primitiveInducingStatement := ApConductor.primitiveInducing

theorem levelOne : levelOneStatement := ApConductor.levelOne

theorem totient : totientStatement := ApConductor.totient

theorem widthConstants : widthConstantsStatement := by
  unfold widthConstantsStatement OrdinaryV89.thetaCircle OrdinaryV89.rho0
  norm_num

theorem ordinaryPrimeEstimates : ordinaryPrimeEstimatesStatement :=
  OrdinaryPrimeEstimates.ordinaryPrimeEstimates

theorem piBound : piBoundStatement := PrimeCounts.piBound

theorem higherPrimePowers : higherPrimePowersStatement := PrimeCounts.higherPrimePowers

theorem weightedMertens : weightedMertensStatement := PrimeCounts.weightedMertens

theorem reciprocalPrimeInterval : reciprocalPrimeIntervalStatement :=
  PrimeCounts.reciprocalPrimeInterval

theorem dyadicPrimesAllEndpoints : dyadicPrimesAllEndpointsStatement :=
  PrimeCounts.dyadicPrimesAllEndpoints

theorem dyadicPrimesHalfOpen : dyadicPrimesHalfOpenStatement := PrimeCounts.dyadicPrimesHalfOpen

theorem primeTail : primeTailStatement := PrimeCounts.primeTail

theorem weightedMangoldt : weightedMangoldtStatement := PrimeCounts.weightedMangoldt

private theorem exp_le_one_add_twice {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    exp d ≤ 1 + 2 * d := by
  apply (exp_bound_div_one_sub_of_interval hd (by linarith)).trans
  apply (div_le_iff₀ (by linarith : 0 < 1 - d)).2
  nlinarith [mul_nonneg hd (show 0 ≤ 1 - 2 * d by linarith)]

private theorem exp_two_lt_eight : exp 2 < 8 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
  have hb : exp 1 ≤ (14 : ℝ) / 5 := exp_one_lt_d9.le.trans (by norm_num)
  calc
    exp 1 * exp 1 ≤ (14 / 5) * (14 / 5) :=
      mul_le_mul hb hb (exp_pos 1).le (by norm_num)
    _ < 8 := by norm_num

private theorem logarithmicRow_subset {T y : ℝ} (hT : 8 ≤ T) (hy : 0 < y) :
    ((Ioc 0 ⌊y * exp (2 / T)⌋₊).filter
        (fun n : ℕ => |Real.log ((n : ℝ) / y)| ≤ 2 / T)) ⊆
      ((Ioc 0 ⌊y + 4 * y / T⌋₊).filter
        (fun n : ℕ => |(n : ℝ) - y| ≤ 4 * y / T)) := by
  let d : ℝ := 2 / T
  have hTp : 0 < T := by linarith
  have hd : 0 ≤ d := div_nonneg (by norm_num) hTp.le
  have hd' : d ≤ 1 / 2 := (div_le_iff₀ hTp).2 (by linarith)
  intro n hn
  obtain ⟨hnI, hlog⟩ := mem_filter.mp hn
  have hnpos : 0 < n := (mem_Ioc.mp hnI).1
  have hratio : 0 < (n : ℝ) / y := div_pos (Nat.cast_pos.mpr hnpos) hy
  have hlo : 1 - d ≤ (n : ℝ) / y :=
    (one_sub_le_exp_neg d).trans ((le_log_iff_exp_le hratio).1 (abs_le.mp hlog).1)
  have hhi : (n : ℝ) / y ≤ 1 + 2 * d :=
    ((log_le_iff_le_exp hratio).1 (abs_le.mp hlog).2).trans (exp_le_one_add_twice hd hd')
  have hscale : 2 * d * y = 4 * y / T := by dsimp [d]; ring
  have hlow := (le_div_iff₀ hy).1 hlo
  have hupp := (div_le_iff₀ hy).1 hhi
  have hdy : 0 ≤ d * y := mul_nonneg hd hy.le
  have hcap : (n : ℝ) ≤ y + 4 * y / T := by nlinarith only [hupp, hscale]
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnpos, Nat.le_floor hcap⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [hlow, hdy, hscale]
  · linarith only [hcap]

theorem logarithmicRow : logarithmicRowStatement := by
  obtain ⟨C, hC, hshort⟩ := ordinaryPrimeEstimates.2.2.2.2
  obtain ⟨A, hA, hpsi⟩ := ordinaryPrimeEstimates.1
  refine ⟨max C (64 * A), hC.trans_le (le_max_left _ _), fun T y hT hy hlarge => ?_⟩
  have hTp : 0 < T := by linarith
  have hmass : 0 ≤ y / T := div_nonneg hy.le hTp.le
  by_cases h8 : 8 ≤ T
  · have hybig : T ^ (2 / OrdinaryV89.rho0) ≤ y :=
      hlarge.resolve_left (not_lt.mpr h8)
    calc
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (logarithmicRow_subset h8 hy)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ C * (y / T) := hshort T y h8 hybig
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hmass
  · have he : exp (2 / T) ≤ 8 :=
      (exp_le_exp.mpr ((div_le_iff₀ hTp).2 (by linarith))).trans exp_two_lt_eight.le
    have hcutoff : y * exp (2 / T) ≤ 8 * y := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left he hy.le
    have hprefix : Chebyshev.psi (8 * y) ≤ A * (8 * y) := by
      by_cases htwo : 2 ≤ 8 * y
      · exact hpsi (8 * y) htwo
      · rw [Chebyshev.psi_eq_zero_of_lt_two (lt_of_not_ge htwo)]
        positivity
    calc
      _ ≤ Chebyshev.psi (8 * y) := by
        unfold Chebyshev.psi
        apply sum_le_sum_of_subset_of_nonneg
        · exact (filter_subset _ _).trans
            (Ioc_subset_Ioc le_rfl (Nat.floor_mono hcutoff))
        · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ A * (8 * y) := hprefix
      _ ≤ (64 * A) * (y / T) := by
        calc
          _ = (8 * A) * (T * (y / T)) := by field_simp
          _ = (8 * A * T) * (y / T) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by
            nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr (le_of_not_ge h8))]) hmass
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hmass

theorem longMeanCutoff : longMeanCutoffStatement := by
  intro L w hL
  have hL' : 0 ≤ L := le_trans zero_le_one hL
  rw [← rpow_natCast_mul hL' 3]
  push_cast
  rw [show 3 * (2 / OrdinaryV89.rho0) = 6 / OrdinaryV89.rho0 by ring]
  exact le_max_right _ _

end ShiftLimits.Analytic.PrimeBasic
