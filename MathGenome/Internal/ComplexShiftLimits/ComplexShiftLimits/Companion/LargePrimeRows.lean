import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.LargePrimeRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RecoverArray
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TwoScaleAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeCorrelation
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate

namespace ComplexShiftLimits.Companion.LargePrimeRows

open OrdinaryV89 (K ProfiniteInt)
open OrdinaryV89.AffineRecords (Factors residueWeight)
open OrdinaryV89.AffineModelSpec (Model CorrelationData)
open OrdinaryV89.CodingRowsSpec (rowAverage rowIndices)
open ArrayProjectionSpec (reference projectedReading shiftedProjectedReading shiftedReading)
open TwoScaleDataSpec

open private norm_prod_sub_le inWord toNat_lt_of_inWord outside shifted_sum_le
  zeroExtend_bounded norm_predictedArray predictionArrays probability
  integrable_row integrable_prime prime_integral prime_nonneg
  prime_mono prime_const prime_norm_sub_le row_norm_sub_le boundary boundary_integrable
  predictedRow predictedRow_integrable fullCorrelation_bounded boundaryCost boundary_prime_le
  phase_integral prime_nonempty
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineLargeCorrelation
open private norm_weight from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecover
open private prefix_ac from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private rowFactor rowFactor_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RecoverArray

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d : CorrelationData k} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

private theorem reading_bounds (e : K ≃ᵐ Circle) (C : PredictionContext A d.period B P ν) :
    ∀ᵐ x ∂law A P ν, ∀ j : Fin k, ∀ l : ℤ, ‖shiftedProjectedReading e A j l x.1‖ ≤ 1 := by
  refine (OrdinaryV89.AffinePrediction.law_fst C).quasiMeasurePreserving.ae
    (p := fun y => ∀ (j : Fin k) (l : ℤ), ‖shiftedProjectedReading e A j l y‖ ≤ 1) ?_
  apply (prefix_ac A (cutoff P)).ae_le
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun l => ?_
  exact (OrdinaryV89.AffineReference.shift_nonsingular A l).quasiMeasurePreserving.ae
    (p := fun y => ‖projectedReading e A j y‖ ≤ 1)
    (ArrayResponse.projectedReading_properties e A j).2.1

private theorem discrepancy_integrable (e : K ≃ᵐ Circle)
    (D : VectorPrediction A d.period B P J ν) (i : Fin (P * J).val) :
    Integrable (fun x => discrepancy e D x i) (law A P ν) := by
  letI := probability D.context
  apply integrable_finsetSum
  intro j _
  apply Integrable.norm (μ := law A P ν)
  apply Integrable.sub
  · exact (integrable_const (1 : ℝ)).mono'
      (show NullMeasurable _ (law A P ν) from
        OrdinaryV89.AffinePrediction.word_measurable D j i).aemeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => D.decode_bounded _ x j i)
  · have hm : NullMeasurable (projectedReading e A j) (reference A) :=
      ((OrdinaryV89.AffineReference.measurable_dilationInvariantUnder A Set.univ _).mp
        ((ArrayResponse.projectedReading_properties e A j).1.mono
          (ArrayResponse.testField_le_dilationInvariant A) le_rfl)).1
    have hs : AEStronglyMeasurable (shiftedProjectedReading e A j i.val) (reference A) :=
      hm.aemeasurable.aestronglyMeasurable.comp_measurePreserving
        (OrdinaryV89.AffineReference.shift_nonsingular A _)
    exact (integrable_const (1 : ℝ)).mono'
      ((hs.mono_ac (prefix_ac A (cutoff P))).comp_measurePreserving
        (OrdinaryV89.AffinePrediction.law_fst D.context))
      ((reading_bounds e D.context).mono fun x hx => hx j i.val)

private def decodedRow (e : K ≃ᵐ Circle) (q : Nat.Primes) (x : Sample k Aux) : ℂ :=
  rowMean ℂ P J q (A.prefixModel.z x.1) (fun i => rowFactor e A d q i.val x.1)

private theorem decodedRow_integrable (e : K ≃ᵐ Circle)
    (C : PredictionContext A d.period B P ν) (q : Nat.Primes) :
    Integrable (decodedRow (A := A) (d := d) (P := P) (J := J) e q) (law A P ν) := by
  letI := probability C
  apply integrable_row
  intro i
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((rowFactor_measurable e A d q i.val).mono_ac (prefix_ac A (cutoff P))).comp_measurePreserving
      (OrdinaryV89.AffinePrediction.law_fst C)
  · filter_upwards [reading_bounds e C] with x hx
    rw [rowFactor, norm_mul, norm_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hx j _))).trans
        (norm_weight A d q i.val x.1)

private def largeError (e : K ≃ᵐ Circle) (D : VectorPrediction A d.period B P J ν) : ℝ :=
  ∫ x, primeMean ℝ (largePrimes P) (fun q =>
    rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy e D x)) ∂law A P ν

private theorem error_nonnegative (e : K ≃ᵐ Circle) (D : VectorPrediction A d.period B P J ν)
    (V : Finset Nat.Primes) :
    0 ≤ ∫ x, primeMean ℝ V (fun q =>
      rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy e D x)) ∂law A P ν := by
  apply integral_nonneg
  intro x
  apply prime_nonneg
  intro q _
  unfold rowMean OrdinaryV89.AffinePredictionSpec.rowMean rowAverage discrepancy
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

-- Translating by a signed multiple of q preserves the row at every in-range site.
private theorem row_error (e : K ≃ᵐ Circle) (D : VectorPrediction A d.period B P J ν)
    (q : Nat.Primes) (x : Sample k Aux)
    (hx : ∀ j : Fin k, ∀ l : ℤ, ‖shiftedProjectedReading e A j l x.1‖ ≤ 1) :
    ‖predictedRow D q x - decodedRow (A := A) (d := d) (P := P) (J := J) e q x‖ ≤
      rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy e D x) +
        ∑ j, boundary (P := P) (J := J) q (A.prefixModel.z x.1) ((q.val : ℤ) * d.shifts j) := by
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  let z := A.prefixModel.z x.1
  let L := (P * J).val
  let R := rowIndices L q.val z
  let s (j : Fin k) := (q.val : ℤ) * d.shifts j
  let f (j : Fin k) (i : Fin L) :=
    ‖word D x j i - shiftedProjectedReading e A j i.val x.1‖
  let insideError (j : Fin k) (i : Fin L) :=
    if hi : inWord L ((i.val : ℤ) + s j) then
      f j ⟨((i.val : ℤ) + s j).toNat, toNat_lt_of_inWord hi⟩ else 0
  let outsideError (j : Fin k) (i : Fin L) := if i ∈ outside L (s j) then (1 : ℝ) else 0
  have hletter (j : Fin k) (i : Fin L) :
      ‖zeroExtendWord (word D x j) ((i.val : ℤ) + s j) -
        shiftedProjectedReading e A j ((i.val : ℤ) + s j) x.1‖ ≤
      insideError j i + outsideError j i := by
    by_cases hi : inWord L ((i.val : ℤ) + s j)
    · have hn : i ∉ outside L (s j) := by simp [outside, hi]
      have hL : ((i.val : ℤ) + s j).toNat < (P * J).val := toNat_lt_of_inWord hi
      simp only [insideError, dite_eq_left hi, outsideError, ite_eq_right hn, add_zero,
        OrdinaryV89.AffinePredictionSpec.zeroExtendWord, ite_eq_left hi.1, dite_eq_left hL, f,
        Int.toNat_of_nonneg hi.1, le_refl]
    · have hn : i ∈ outside L (s j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hz : zeroExtendWord (word D x j) ((i.val : ℤ) + s j) = 0 := by
        unfold zeroExtendWord OrdinaryV89.AffinePredictionSpec.zeroExtendWord
        split_ifs with h₀ hL
        · exact False.elim (hi ⟨h₀, by omega⟩)
        all_goals rfl
      simpa only [insideError, dite_eq_right hi, outsideError, ite_eq_left hn, hz,
        zero_sub, norm_neg, zero_add] using hx j ((i.val : ℤ) + s j)
  have hsite (i : Fin L) :
      ‖predictedArray d D (D.context.message x) x q i - rowFactor e A d q i.val x.1‖ ≤
      ∑ j, (insideError j i + outsideError j i) := by
    change ‖recoveryWeight A d q i.val x.1 *
      (∏ j, zeroExtendWord (word D x j) ((i.val : ℤ) + s j)) -
        recoveryWeight A d q i.val x.1 *
          (∏ j, shiftedProjectedReading e A j ((i.val : ℤ) + s j) x.1)‖ ≤ _
    rw [← mul_sub, norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (norm_weight A d q i.val x.1)).trans
      (norm_prod_sub_le _ _ _ (fun j => zeroExtend_bounded (D.decode_bounded _ _ j) _)
        (fun j => hx j _))).trans (Finset.sum_le_sum fun j _ => hletter j i)
  refine (row_norm_sub_le q z _ _).trans ?_
  change ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, _) ≤
    ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, ∑ j, f j i) +
      ∑ j, ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, outsideError j i)
  rw [← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum fun i _ => hsite i).trans ?_
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := R) (f := fun i j => insideError j i),
    Finset.sum_comm (s := R) (f := fun i j => outsideError j i),
    Finset.sum_comm (s := R) (f := fun i j => f j i)]
  exact add_le_add (Finset.sum_le_sum fun j _ =>
    shifted_sum_le q z (d.shifts j) (f j) (fun _ => norm_nonneg _)) le_rfl

private def recoveredMean (e : K ≃ᵐ Circle) (_D : VectorPrediction A d.period B P J ν) : ℂ :=
  ∫ x, primeMean ℂ (largePrimes P)
    (fun q => decodedRow (A := A) (d := d) (P := P) (J := J) e q x) ∂law A P ν

private def predictedMean (D : VectorPrediction A d.period B P J ν) : ℂ :=
  ∫ x, primeMean ℂ (largePrimes P) (fun q => predictedRow D q x) ∂law A P ν

private theorem predicted_sub_recovered (e : K ≃ᵐ Circle)
    (D : VectorPrediction A d.period B P J ν) :
    ‖predictedMean D - recoveredMean e D‖ ≤ largeError e D + boundaryCost d J := by
  let V := largePrimes P
  let E (q : Nat.Primes) (x : Sample k Aux) :=
    rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy e D x)
  let H (q : Nat.Primes) (x : Sample k Aux) :=
    ∑ j, boundary (P := P) (J := J) q (A.prefixModel.z x.1) ((q.val : ℤ) * d.shifts j)
  have hE (q : Nat.Primes) : Integrable (E q) (law A P ν) :=
    integrable_row q _ (discrepancy_integrable e D)
  have hH (q : Nat.Primes) : Integrable (H q) (law A P ν) :=
    integrable_finsetSum _ fun j _ => boundary_integrable D.context q _
  have hBoundary : (∫ x, primeMean ℝ V (fun q => H q x) ∂law A P ν) ≤ boundaryCost d J := by
    rw [prime_integral _ H (fun q _ => hH q),
      ← prime_const V (prime_nonempty P) (boundaryCost d J)]
    exact prime_mono fun q hq => boundary_prime_le D.context q hq
  unfold predictedMean recoveredMean
  rw [← integral_sub (integrable_prime V _ (fun q _ => predictedRow_integrable D q))
    (integrable_prime V _ (fun q _ => decodedRow_integrable (J := J) e D.context q))]
  refine (norm_integral_le_of_norm_le
    ((integrable_prime V E (fun q _ => hE q)).add (integrable_prime V H (fun q _ => hH q)))
    ?_).trans ?_
  · filter_upwards [reading_bounds e D.context] with x hx
    refine (prime_norm_sub_le _ _ _).trans
      ((prime_mono fun q _ => row_error e D q x hx).trans_eq ?_)
    change (1 / (V.card : ℝ)) * (∑ q ∈ V, (E q x + H q x)) =
      (1 / (V.card : ℝ)) * (∑ q ∈ V, E q x) + (1 / (V.card : ℝ)) * (∑ q ∈ V, H q x)
    rw [Finset.sum_add_distrib, mul_add]
  · change (∫ x, primeMean ℝ V (fun q => E q x) +
        primeMean ℝ V (fun q => H q x) ∂law A P ν) ≤ _
    rw [integral_add (integrable_prime V E (fun q _ => hE q))
      (integrable_prime V H (fun q _ => hH q))]
    exact add_le_add_right hBoundary _

private theorem recovered_lower (e : K ≃ᵐ Circle) (D : VectorPrediction A d.period B P J ν)
    (hP : d.period.val ≤ P.val) (γ : ℂ)
    (hγ : A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
      (fun y => residueWeight d.weight d.period (A.prefixModel.z y) *
        ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedReading e A j (d.shifts j) y) = γ) :
    ‖γ‖ / 2 ≤ ‖recoveredMean e D‖ := by
  letI := D.context.auxiliary_probability
  let V := largePrimes P
  let c (q : Nat.Primes) : ℝ := (q.val : ℝ) / (2 * (P.val : ℝ))
  have hrec (q : Nat.Primes) (hq : q ∈ V) :
      (∫ x, decodedRow (A := A) (d := d) (P := P) (J := J) e q x ∂law A P ν) =
        (c q : ℂ) * γ := by
    have hlt := hP.trans_lt ((OrdinaryV89.AffinePrediction.memLargePrimes P q).mp hq).1
    have hcop := Nat.coprime_of_lt_prime d.period.property.ne' hlt q.property
    simpa [decodedRow, rowFactor, c] using RecoverArray.recoverCorrelation
      e A d P J ν q hq hcop γ hγ 0
  have hmean : recoveredMean e D = (primeMean ℝ V c : ℂ) * γ := by
    unfold recoveredMean
    rw [prime_integral V _ (fun q _ => decodedRow_integrable (J := J) e D.context q)]
    change (1 / (V.card : ℂ)) * (∑ q ∈ V,
      ∫ x, decodedRow (A := A) (d := d) (P := P) (J := J) e q x ∂law A P ν) =
      ((1 / (V.card : ℝ) * (∑ q ∈ V, c q) : ℝ) : ℂ) * γ
    rw [Finset.sum_congr rfl hrec, ← Finset.sum_mul, ← mul_assoc]
    push_cast
    rfl
  have hhalf : 1 / 2 ≤ primeMean ℝ V c := by
    rw [← prime_const V (prime_nonempty P) (1 / 2 : ℝ)]
    apply prime_mono
    intro q hq
    have hq' : (P.val : ℝ) ≤ q.val := by
      exact_mod_cast ((OrdinaryV89.AffinePrediction.memLargePrimes P q).mp hq).1.le
    change 1 / 2 ≤ (q.val : ℝ) / (2 * (P.val : ℝ))
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [hmean, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  convert mul_le_mul_of_nonneg_right hhalf (norm_nonneg γ) using 1
  ring

theorem lowerCorrelation : LargePrimeRowsSpec.lowerCorrelationStatement := by
  intro k v e A d B Aux _ P J ν D M γ hγ hSuccess
  obtain ⟨hB, hP, hJ, hM, hRate, hErr⟩ := hSuccess
  have hphase : Tendsto (fun n => OrdinaryV89.AffinePhaseAverageSpec.error
      (D n).context (predictionArrays (D n)) true) atTop (𝓝 0) := by
    exact TwoScaleAverage.phaseAverage A d.period B hB Aux P J ν (fun n => (D n).context)
      (fun n => predictionArrays (D n)) M hP hJ hM hRate true
      ⟨1, fun n => ae_of_all _ fun x q _ i => norm_predictedArray (D n) _ x q i⟩
  have hlarge : Tendsto (fun n => largeError e (D n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => error_nonnegative e (D n) _)
      (fun n => le_add_of_nonneg_right (error_nonnegative e (D n) (smallPrimes B (P n)))) hErr
  have hboundary : Tendsto (fun n => boundaryCost d (J n)) atTop (𝓝 0) := by
    unfold boundaryCost
    exact tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hJ)
  have herror := (hlarge.add hboundary).add hphase
  simp only [add_zero] at herror
  refine (le_liminf_iff'
    (isCoboundedUnder_ge_of_le (x := 1) atTop (fun n => fullCorrelation_bounded (D n)))
    (isBoundedUnder_of ⟨0, fun _ => norm_nonneg _⟩)).2 ?_
  intro y hy
  filter_upwards [tendsto_atTop.mp hP d.period.val,
    (tendsto_order.mp herror).2 (‖γ‖ / 2 - y) (sub_pos.mpr hy)] with n hp he
  have hZ := recovered_lower e (D n) hp γ hγ
  have hR := predicted_sub_recovered e (D n)
  have hF := phase_integral (D n)
  change ‖predictedMean (D n) - fullCorrelation d (D n)‖ ≤ _ at hF
  have h₁ := norm_sub_norm_le (recoveredMean e (D n)) (predictedMean (D n))
  rw [norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le (predictedMean (D n)) (fullCorrelation d (D n))
  change y ≤ ‖fullCorrelation d (D n)‖
  linarith

end

end ComplexShiftLimits.Companion.LargePrimeRows
