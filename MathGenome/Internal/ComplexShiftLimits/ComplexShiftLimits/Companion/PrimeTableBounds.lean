import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTableBounds
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Families
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.AveragedWeights
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits.Companion.PrimeTableBounds

open Filter OrdinaryV89 ShiftLimits.Coding
open CodingTableSpec CodingTestsSpec CodingBackgroundSpec
open CodingSameSpec (RowChoice)
open CodingMessageSpec (alphabet)
open scoped BigOperators

universe u

theorem tableLaws : PrimeTableBoundsSpec.tableLawsStatement :=
  Families.tableLaws

theorem stepLaws : PrimeTableBoundsSpec.stepLawsStatement := by
  intro κ hκ hκ₁ B hB
  have hlevel : ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) (j : Fin (height κ)),
      ∑ x : LevelDraw a j, levelMass a j x = 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := tableLaws
    exact h κ hκ hκ₁
  filter_upwards [hlevel, CodingFamilies.nonempty κ hκ hκ₁ B hB] with N hl hf
  intro a E r
  cases r with
  | level j =>
      exact ⟨CodingTable.levelMassNonnegative κ N a j, hl a j⟩
  | test t d hd =>
      have ht : (testPrimes B (scale a) t).Nonempty := hf.2 a (.inr (.inr t))
      refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
      change (∑ _ : ↥(testPrimes B (scale a) t), ((testPrimes B (scale a) t).card : ℝ)⁻¹) = 1
      simp [nsmul_eq_mul, Nat.cast_ne_zero.mpr ht.card_ne_zero]

theorem longSampleLaw : PrimeTableBoundsSpec.longSampleLawStatement.{u} :=
  Families.longSampleLaw

theorem conditionalMean : PrimeTableBoundsSpec.conditionalMeanStatement.{u} :=
  AveragedWeights.conditionalMean

theorem familyBounds : PrimeTableBoundsSpec.familyBoundsStatement :=
  Families.familyBounds

theorem initialMessage : PrimeTableBoundsSpec.initialMessageStatement.{u} :=
  Families.initialMessage

open private count_first from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilies
open private card_firstSteps from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessage

theorem alphabetBound : PrimeTableBoundsSpec.alphabetBoundStatement.{u} := by
  classical
  intro Ω mΩ M V
  let K := (V.finite_range.insert (0 : ℝ)).toFinset.card
  have hK : (1 : ℝ) ≤ K := by
    exact_mod_cast Finset.card_pos.mpr
      (show (V.finite_range.insert (0 : ℝ)).toFinset.Nonempty from
        ⟨0, (V.finite_range.insert (0 : ℝ)).mem_toFinset.mpr (Set.mem_insert 0 _)⟩)
  have hlog := Real.log_nonneg hK
  refine ⟨Real.log K + 1, by linarith, ?_⟩
  intro κ hκ _
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN a
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hNr
  have hcount := count_first a (firstLevel hκ) rfl (Nat.zero_lt_one.trans_le hN)
  have hexponent : -gamma κ * height κ ≤ (-25 : ℝ) := by
    have hh : 400 / κ ≤ (height κ : ℝ) := Nat.le_ceil _
    have hh' := (div_le_iff₀ hκ).mp hh
    unfold gamma
    nlinarith
  have hsteps : ((firstSteps a hκ).card : ℝ) ≤ scale a * (N : ℝ) ^ (-25 : ℝ) := by
    rw [card_firstSteps]
    exact hcount.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hNr hexponent) (Nat.cast_nonneg _))
  have hcard : (alphabet V a hκ).card = (K ^ N) ^ (firstSteps a hκ).card := by
    simp [alphabet, Fintype.card_piFinset, K]
  have hpow : (N : ℝ) ^ (-25 : ℝ) * N = (N : ℝ) ^ (-24 : ℝ) := by
    nth_rw 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    norm_num
  rw [hcard, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  calc
    _ ≤ (scale a * (N : ℝ) ^ (-25 : ℝ)) * ((N : ℝ) * (Real.log K + 1)) :=
      mul_le_mul hsteps (mul_le_mul_of_nonneg_left (by linarith) hNpos.le)
        (mul_nonneg hNpos.le hlog) (by positivity)
    _ = _ := by rw [← hpow]; ring

end ComplexShiftLimits.Companion.PrimeTableBounds
