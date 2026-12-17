import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SmallPrimeRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TwoScaleAverage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.SmallPrimeRows

open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineRecords (Factors PositiveRecord)
open OrdinaryV89.AffinePhaseAverageSpec (Arrays primeFamily)
open OrdinaryV89.AffineSmallRowsSpec (baseDensity blockSlots blockPowerMean)
open OrdinaryV89.AffineSmallRows (cube_array density_bound)
open TwoScaleDataSpec

open private prefix_ac_reference sample_integrable prime_rows_integrable array_integrable
  density_measurable density_zero norm_weighted_sub_le smallRow_nonneg
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
open private prime_card_lower scale_tendsto
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage

noncomputable section

variable {k : ℕ} {v : Factors k} {A : Model v} {d₀ : ℕ+} {B : ℕ}
  {Aux : Type} [MeasurableSpace Aux] {P J : ℕ+} {ν : Measure Aux}

private def rowAverage {E : Type*} [Field E] (x : Sample k Aux)
    (F : Fin (P * J).val → E) : E :=
  primeMean E (smallPrimes B P) (fun r => rowMean E P J r (A.prefixModel.z x.1) F)

private theorem projectedLetter (e : K ≃ᵐ Circle) (D : VectorPrediction A d₀ B P J ν)
    (j : Fin k) (i : ℕ) :
    let z := fun x : Sample k Aux =>
      ArrayProjectionSpec.shiftedProjectedReading e A j (i : ℤ) x.1
    AEMeasurable z (law A P ν) ∧ ∀ᵐ x ∂law A P ν, ‖z x‖ ≤ 1 := by
  dsimp only
  let Z := ArrayProjectionSpec.projectedReading e A j
  have hm : Measurable[ArrayProjectionSpec.completedSpace A] Z :=
    stronglyMeasurable_condExp.measurable.mono
      (OrdinaryV89.AffineFields.testField_le_completedSpace A) le_rfl
  have ha : AEMeasurable Z (ArrayProjectionSpec.reference A) :=
    (show NullMeasurable Z (ArrayProjectionSpec.reference A) from hm).aemeasurable
  have hb : ∀ᵐ y ∂ArrayProjectionSpec.reference A, ‖Z y‖ ≤ 1 := by
    rw [← (ArrayProjectionSpec.reference A).ae_completion]
    exact ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ fun y =>
      (DiskCodesSpec.decodeReading e (y.val.2.2.2 j 1 0)).property)
  have hs := (A.prefixModel.shift_preserves (cutoff P)).iterate i
  have hshift : OrdinaryV89.AffineFieldsSpec.shiftAt A (i : ℤ) =
      ((A.prefixModel.S : PositiveRecord k → PositiveRecord k)^[i]) := by
    simp [OrdinaryV89.AffineFieldsSpec.shiftAt, Equiv.Perm.coe_pow]
  simp only [ArrayProjectionSpec.shiftedProjectedReading, hshift, Function.comp_apply]
  have hmap := hs.comp (OrdinaryV89.AffinePrediction.law_fst D.context)
  exact ⟨(ha.mono_ac prefix_ac_reference).comp_quasiMeasurePreserving hmap.quasiMeasurePreserving,
    hmap.quasiMeasurePreserving.ae (prefix_ac_reference.ae_le hb)⟩

private theorem discrepancyIntegrable (e : K ≃ᵐ Circle)
    (D : VectorPrediction A d₀ B P J ν) (i : Fin (P * J).val) :
    Integrable (fun x => discrepancy e D x i) (law A P ν) := by
  apply integrable_finsetSum
  intro j _
  obtain ⟨hz, hb⟩ := projectedLetter e D j i.val
  have hw := (show NullMeasurable (fun x => word D x j i) (law A P ν) from
    OrdinaryV89.AffinePrediction.word_measurable D j i).aemeasurable
  exact ((sample_integrable D.context _ 1 hw
    (ae_of_all _ fun x => D.decode_bounded _ _ _ _)).sub
      (sample_integrable D.context _ 1 hz hb)).norm

private theorem replacedIntegrable (e : K ≃ᵐ Circle)
    (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) (i : Fin (P * J).val) :
    Integrable (fun x => replacedDensity e D hk x i) (law A P ν) := by
  let T := NullMeasurableSpace (Sample k Aux) (law A P ν)
  let bj := (blockSlots P J).symm i
  let Z : T → ℂ := fun x =>
    ArrayProjectionSpec.shiftedProjectedReading e A ⟨0, hk⟩ (i.val : ℤ) x.1
  obtain ⟨hz, hb⟩ := projectedLetter e D ⟨0, hk⟩ i.val
  have hm : Measurable (fun x : T => baseDensity k P (firstBlock D hk x bj.1) bj.2 (Z x)) :=
    density_measurable k P _ _ _ (fun j => OrdinaryV89.AffinePrediction.word_measurable D _ _)
      hz.nullMeasurable
  refine sample_integrable D.context _ (((k + 1 : ℕ) : ℝ) ^ (k + 1))
      (show NullMeasurable _ (law A P ν) from hm).aemeasurable ?_
  filter_upwards [hb] with x hx
  have hx' : ‖Z x - 0‖ ≤ 1 := by simpa [Z] using hx
  change ‖baseDensity k P (firstBlock D hk x bj.1) bj.2 (Z x)‖ ≤ _
  simpa only [density_zero, sub_zero] using
    (density_bound k P (firstBlock D hk x bj.1) bj.2 (Z x) 0
      (fun j => D.decode_bounded _ _ _ _)).trans
      (mul_le_of_le_one_right (by positivity) hx')

private theorem rowReplacementBound (e : K ≃ᵐ Circle)
    (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) (x : Sample k Aux) :
    ‖rowAverage (A := A) (B := B) x (cubeArrays D hk (D.context.message x) x) -
      rowAverage (A := A) (B := B) x (replacedDensity e D hk x)‖ ≤
      ((k + 1 : ℕ) : ℝ) ^ (k + 1) * rowAverage (A := A) (B := B) x (discrepancy e D x) := by
  classical
  let F := cubeArrays D hk (D.context.message x) x
  let G := replacedDensity e D hk x
  let δ := discrepancy e D x
  let C : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1)
  have hsite (i) : ‖F i - G i‖ ≤ C * δ i := by
    refine (density_bound k P _ _ _ _ (fun j => D.decode_bounded _ _ _ _)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.single_le_sum (fun j _ => norm_nonneg
      (word D x j i - ArrayProjectionSpec.shiftedProjectedReading e A j (i.val : ℤ) x.1))
        (Finset.mem_univ (⟨0, hk⟩ : Fin k))
  let z := A.prefixModel.z x.1
  simp only [rowAverage, primeMean, OrdinaryV89.AffinePredictionSpec.primeMean]
  simpa only [norm_div, norm_one, Complex.norm_natCast] using
    norm_weighted_sub_le (smallPrimes B P) (1 / ((smallPrimes B P).card : ℂ))
      (fun r => rowMean ℂ P J r z F) (fun r => rowMean ℂ P J r z G)
      (fun r => rowMean ℝ P J r z δ) C (fun r _ => by
        let : NeZero r.val := ⟨r.property.ne_zero⟩
        simpa only [OrdinaryV89.AffinePredictionSpec.rowMean, OrdinaryV89.CodingRowsSpec.rowAverage,
          norm_div, Complex.norm_natCast] using
          norm_weighted_sub_le
            (OrdinaryV89.CodingRowsSpec.rowIndices (P * J).val r.val z)
            ((r.val : ℂ) / ((P * J).val : ℂ)) F G δ C (fun i _ => hsite i))

private theorem integralBlockPowerMean (D : VectorPrediction A d₀ B P J ν) (hk : 0 < k) :
    (∫ x, blockPowerMean D hk x ∂law A P ν) = (cubeMoment D hk : ℂ) := by
  simp only [cubeMoment, blockMoment, OrdinaryV89.AffineLargeBlocksSpec.blockMoment]
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  simp [blockPowerMean, LocalUniformity.finiteAverage, Finset.expect_eq_sum_div_card]

set_option maxHeartbeats 1000000 in
theorem smallPrimeRows : SmallPrimeRowsSpec.smallPrimeRowsStatement := by
  intro k v A d₀ B hk e Aux _ P J ν D M success
  rcases success with ⟨hB, hP, hJ, hSupport, hRate, hError⟩
  let hk' : 0 < k := by omega
  let C : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1)
  let μ n := law A (P n) (ν n)
  let F n x := cubeArrays (D n) hk' ((D n).context.message x) x
  let G n := replacedDensity e (D n) hk'
  let rows n (x : Sample k (Aux n)) (f : Fin (P n * J n).val → ℂ) :=
    rowAverage (A := A) (B := B) x f
  let I n x := intervalMean ℂ (P n) (J n) (F n x)
  let R n (x : Sample k (Aux n)) :=
    rowAverage (A := A) (B := B) x (discrepancy e (D n) x)
  let arrays (n : ℕ) : Arrays (D n).context (J n) :=
    ⟨fun m x _ i => cubeArrays (D n) hk' m x i, fun m _ i => (cube_array (D n) hk').1 m i⟩
  have hphase := TwoScaleAverage.phaseAverage A d₀ B hB Aux P J ν
    (fun n => (D n).context) arrays M hP hJ hSupport hRate false
    ⟨C, fun n => ae_of_all _ fun x _ _ i => (cube_array (D n) hk').2.1 _ x i⟩
  have hintF (n) : Integrable (fun x => rows n x (F n x)) (μ n) :=
    prime_rows_integrable ℂ _ _ (array_integrable (D n) hk')
  have hintG (n) : Integrable (fun x => rows n x (G n x)) (μ n) :=
    prime_rows_integrable ℂ _ _ (replacedIntegrable e (D n) hk')
  have hintI (n) : Integrable (I n) (μ n) :=
    (integrable_finsetSum Finset.univ fun i _ => array_integrable (D n) hk' i).const_mul _
  have hintR (n) : Integrable (R n) (μ n) :=
    prime_rows_integrable ℝ _ _ (discrepancyIntegrable e (D n))
  have hmark : Tendsto (fun n => (∫ x, I n x ∂μ n) -
      (∫ x, rows n x (F n x) ∂μ n)) atTop (𝓝 0) := by
    obtain ⟨c, hc, hcard⟩ := prime_card_lower (B := B) (by have := hB.1; omega) false
    apply squeeze_zero_norm' _ hphase
    filter_upwards [hP.eventually hcard, tendsto_atTop.mp (scale_tendsto P hP) 1] with n hn hs
    have hpos : 0 < (smallPrimes B (P n)).card := by
      have h := hn (P n) rfl
      change _ ≤ ((smallPrimes B (P n)).card : ℝ) at h
      exact_mod_cast (mul_pos hc (show 0 < _ by linarith only [hs])).trans_le h
    have hne : ((smallPrimes B (P n)).card : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [norm_sub_rev, ← integral_sub (hintF n) (hintI n)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1
    funext x
    simp only [primeFamily, Bool.false_eq_true, ite_false, arrays, I, rows, rowAverage, F,
      OrdinaryV89.AffinePredictionSpec.primeMean, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
  have hreplace : Tendsto (fun n => (∫ x, rows n x (F n x) ∂μ n) -
      (∫ x, rows n x (G n x) ∂μ n)) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun n => C * combinedError e (D n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul hError
    apply squeeze_zero_norm _ hscaled
    intro n
    rw [← integral_sub (hintF n) (hintG n)]
    refine (norm_integral_le_of_norm_le ((hintR n).const_mul C)
      (ae_of_all _ (rowReplacementBound e (D n) hk'))).trans ?_
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold combinedError
    apply le_add_of_nonneg_left
    exact integral_nonneg fun x => smallRow_nonneg _ _ _ fun i =>
      Finset.sum_nonneg fun j _ => norm_nonneg _
  have hsum := hmark.add hreplace
  simp only [zero_add, sub_add_sub_cancel] at hsum
  have hmoment (n : ℕ) : (∫ x, I n x ∂μ n) = (cubeMoment (D n) hk' : ℂ) := by
    simpa only [I, F, (cube_array (D n) hk').2.2] using integralBlockPowerMean (D n) hk'
  simpa only [hmoment, rows, rowAverage, G, μ] using hsum

end

end ComplexShiftLimits.Companion.SmallPrimeRows
