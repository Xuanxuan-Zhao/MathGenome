import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTableEstimates
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.FamilySampling
import Batteries.Tactic.OpenPrivate

open Filter OrdinaryV89 ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.CTableEstimates

open CTableEstimatesSpecs

universe u v

theorem familyBounds : familyBoundsStatement :=
  PrimeTableBounds.familyBounds

theorem conditionalPhases : conditionalPhasesStatement.{u} :=
  CTables.conditionalPhases

open private count_first from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies
open private card_firstSteps from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessage

theorem paddedAlphabetLogBound : paddedAlphabetLogBoundStatement.{u} := by
  intro Ω _ M V
  let K : ℕ := 1 + V.finite_range.toFinset.card
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by dsimp [K]; omega)
  have hlog := Real.log_nonneg hK
  refine ⟨Real.log K + 1, by linarith, ?_⟩
  intro κ hκ hκ₁
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN a
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hNr
  let j := CodingBackgroundSpec.firstLevel hκ
  have hcount := count_first a j rfl (Nat.zero_lt_one.trans_le hN)
  have hexponent : -CodingTableSpec.gamma κ * CodingTableSpec.height κ ≤ (-25 : ℝ) := by
    have hh : 400 / κ ≤ (CodingTableSpec.height κ : ℝ) := Nat.le_ceil _
    have hh' := (div_le_iff₀ hκ).mp hh
    unfold CodingTableSpec.gamma
    nlinarith
  have hsteps : ((CTables.firstSteps a hκ).card : ℝ) ≤
      CodingTableSpec.scale a * (N : ℝ) ^ (-25 : ℝ) := by
    change ((CodingBackgroundSpec.firstSteps a hκ).card : ℝ) ≤ _
    rw [card_firstSteps]
    exact hcount.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNr hexponent) (Nat.cast_nonneg _))
  have hpow : (N : ℝ) ^ (-25 : ℝ) * N = (N : ℝ) ^ (-24 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    norm_num
  rw [CTables.paddedAlphabetCard, Nat.cast_pow, Real.log_pow]
  change ((N * (CTables.firstSteps a hκ).card : ℕ) : ℝ) * Real.log K ≤
    (Real.log K + 1) * CodingTableSpec.scale a * (N : ℝ) ^ (-24 : ℝ)
  rw [Nat.cast_mul]
  calc
    _ ≤ (N : ℝ) * (CodingTableSpec.scale a * (N : ℝ) ^ (-25 : ℝ)) * Real.log K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsteps hNpos.le) hlog
    _ = Real.log K * CodingTableSpec.scale a * (N : ℝ) ^ (-24 : ℝ) := by rw [← hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem weightEqPrimeWeight : weightEqPrimeWeightStatement := by
  intro F hF z
  change CodingAveragedWeightsSpec.weight F z = CodingRowsSpec.primeWeight ℝ F hF z
  simp only [CodingAveragedWeightsSpec.weight, CodingRowsSpec.primeWeight, one_div]

theorem blockPrimeCoprime : blockPrimeCoprimeStatement.{u} :=
  FamilySampling.blockPrimeCoprime

theorem decodedRowSampling : decodedRowSamplingStatement.{u,v} :=
  FamilySampling.decodedRowSampling

theorem pairedRowSampling : pairedRowSamplingStatement.{u,v} :=
  FamilySampling.pairedRowSampling

theorem rateTendsToZero : rateTendsToZeroStatement :=
  FamilySampling.rateTendsToZero

theorem secondMoment : secondMomentStatement :=
  FamilySampling.secondMoment

/-- Row descent gives domination at the common original cutoff before the
table average is taken. The Haar moment is applied to that averaged weight. -/
theorem sameSample : sameSampleStatement.{u} :=
  FamilySampling.sameSample

end ArithmeticShiftLaws.CTableEstimates
