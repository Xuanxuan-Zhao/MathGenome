import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RowOperations
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Descent
import Batteries.Tactic.OpenPrivate

open MeasureTheory OrdinaryV89
open CodingRowsSpec (rowAverage rowIndices)

namespace ComplexShiftLimits.Companion.RowOperations

open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private rowAverage_one_eq divides_mul_iff from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

theorem rowMean : RowOperationsSpec.rowMean := by
  intro Ω _ A c L s _ _
  have hm : Measurable (fun z => rowAverage ℝ L s z (fun _ => 1)) := by
    simp_rw [rowAverage_one_eq]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
    apply measurable_const.indicator
    change MeasurableSet ((fun z : ProfiniteInt =>
      ProfiniteInt.residue s (z + (i.val : ProfiniteInt))) ⁻¹' {0})
    exact ((ProfiniteInt.continuous_residue s).comp
      (continuous_id.add continuous_const)).measurable (measurableSet_singleton _)
  calc
    _ = ∫ z, rowAverage ℝ L s z (fun _ => 1) ∂ProfiniteInt.haar := by
      rw [← haar_map A c]
      exact (integral_map A.measurable_z.aemeasurable hm.aestronglyMeasurable).symm
    _ = 1 :=
      CodingRowLaws.rowMean ProfiniteInt.haar id ⟨measurable_id, Measure.map_id⟩ L s

theorem rowIntersection : RowOperationsSpec.rowIntersection :=
  ShiftLimits.Coding.Descent.rowIntersection

theorem rowAverageAtPhase : RowOperationsSpec.rowAverageAtPhase :=
  CommonData.rowAverageAtPhase

theorem rowIntersectionCountMean : RowOperationsSpec.rowIntersectionCountMean := by
  intro Ω _ A c L s t _ _ _ hst
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have ht : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  have hrows (z : ProfiniteInt) :
      rowIndices L s z ∩ rowIndices L t z = rowIndices L (s * t) z := by
    ext i
    simp [rowIndices, divides_mul_iff s t hst]
  have hcount (z : ProfiniteInt) :
      ((rowIndices L s z ∩ rowIndices L t z).card : ℝ) =
        ((L : ℝ) / ((s : ℝ) * t)) * rowAverage ℝ L (s * t) z (fun _ => 1) := by
    rw [hrows, rowAverage, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul]
    field_simp
  simp_rw [hcount]
  rw [integral_const_mul, rowMean A c L (s * t), mul_one]

theorem primeRowIntersectionBounds : RowOperationsSpec.primeRowIntersectionBounds := by
  intro Ω _ A c N P _ _ s t a b hst ha hs₁ hs₂ ht₁ ht₂
  have hs : 0 < s.val := s.property.pos
  have ht : 0 < t.val := t.property.pos
  have hcop : s.val.Coprime t.val :=
    (Nat.coprime_primes s.property t.property).2 (fun h => hst (Subtype.ext h))
  simp only [rowIntersectionCountMean A c (N * P) s.val t.val hcop, Nat.cast_mul]
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne P))
  have hs' : (0 : ℝ) < s.val := Nat.cast_pos.mpr hs
  have ht' : (0 : ℝ) < t.val := Nat.cast_pos.mpr ht
  have hbP : 0 < b * (P : ℝ) := hs'.trans_le hs₂
  have haP : 0 < a * (P : ℝ) := mul_pos ha hP
  have hl := mul_le_mul hs₁ ht₁ haP.le hs'.le
  have hu := mul_le_mul hs₂ ht₂ ht'.le hbP.le
  have hN : 0 ≤ (N : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP.le
  have hratio (d : ℝ) (hdP : 0 < d * (P : ℝ)) :
      ((N : ℝ) * P) / ((d * P) * (d * P)) = ((N : ℝ) / P) / d ^ 2 := by
    have hd : d ≠ 0 := fun h => by simp [h] at hdP
    field_simp
  constructor
  · rw [← hratio b hbP]
    exact div_le_div_of_nonneg_left hN (mul_pos hs' ht') hu
  · rw [← hratio a haP]
    exact div_le_div_of_nonneg_left hN (mul_pos haP haP) hl

theorem primeWeightMean : RowOperationsSpec.primeWeightMean :=
  ShiftLimits.Coding.Descent.primeWeightMean

theorem primeWeightSecondMoment : RowOperationsSpec.primeWeightSecondMoment :=
  ShiftLimits.Coding.Descent.primeWeightSecondMoment

theorem primeWeightsIndependent : RowOperationsSpec.primeWeightsIndependent :=
  ShiftLimits.Coding.Descent.primeWeightsIndependent

end ComplexShiftLimits.Companion.RowOperations
