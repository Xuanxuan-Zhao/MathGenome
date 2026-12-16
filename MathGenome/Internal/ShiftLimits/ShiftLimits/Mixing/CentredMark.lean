import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredMark
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.CentredMark

open OrdinaryV89 (ProfiniteInt)
open OrdinaryV89.CodingRowsSpec (rowAverage rowIndices)
open OrdinaryV89.AffineFieldsSpec (shiftAt shiftedProjectedReading)
open OrdinaryV89.AffinePredictionSpec
open OrdinaryV89.AffineSmallRowsSpec (baseDensity blockSlots smallRowMean cubeArrays blockPowerMean)
open OrdinaryV89.AffineSmallRows (cube_array density_bound)
open ShiftLimits.VaryingRecordsSpec (Model)
open ShiftLimits.CentredSpec (centrePrediction centreValue)
open ShiftLimits.CentredMarkSpec (blockFormulaStatement centredMarkStatement)

open private slots_apply density_zero density_measurable norm_weighted_sub_le
  projected_measurable_bound sample_integrable prime_rows_integrable discrepancy_integrable
  array_integrable smallRow_nonneg
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineSmallRows
open private shiftAt_val from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private prime_card_lower scale_tendsto
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage

noncomputable section

abbrev markedDensity := @CentredMarkSpec.markedDensity
abbrev markedMean := @CentredMarkSpec.markedMean

variable {k : ℕ} {hk : 2 ≤ k} {A : Model k hk}
  {B : ℕ} {P J : ℕ+} {Aux : Type} [MeasurableSpace Aux] {ν : Measure Aux}

private theorem markedDensity_block (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (D : VectorPrediction A 1 B P J ν) (x : Sample k Aux) (b : Fin J.val) (j : Fin P.val) :
    CentredMarkSpec.markedDensity μ hμ D x (blockSlots P J (b, j)) =
      baseDensity k P (firstBlock (centrePrediction μ hμ D) (by omega) x b) j
        (CentredSpec.projectedReading A μ ⟨0, by omega⟩
          (shiftAt A ((b.val * P.val + j.val : ℕ) : ℤ) x.1)) := by
  unfold CentredMarkSpec.markedDensity
  rw [Equiv.symm_apply_apply, slots_apply]
  rfl

theorem block_formula : @blockFormulaStatement := by
  classical
  intro k hk A B P J Aux _ ν μ hμ D x
  unfold CentredMarkSpec.markedMean smallRowMean primeMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  unfold rowMean rowAverage rowIndices
  rw [Finset.sum_filter, ← (blockSlots P J).sum_comp, Fintype.sum_prod_type]
  have hslot (b : Fin J.val) (j : Fin P.val) :
      (blockSlots P J (b, j)).val = b.val * P.val + j.val := by
    rw [slots_apply]
    rfl
  simp only [Finset.mul_sum, markedDensity_block, hslot, Finset.sum_filter, mul_ite, mul_zero]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  split
  · have hL : ((P * J).val : ℂ) = (P.val : ℂ) * (J.val : ℂ) := by
      change ((P.val * J.val : ℕ) : ℂ) = _
      exact Nat.cast_mul _ _
    rw [hL]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rfl

omit [MeasurableSpace Aux] in
private theorem shifted_centre (μ : ℂ) (j : Fin k) (x : Sample k Aux) (i : ℕ) :
    CentredSpec.projectedReading A μ j (shiftAt A (i : ℤ) x.1) =
      centreValue μ j (x.1.val.2.2.1 j : ℂ) (shiftedProjectedReading A j (i : ℤ) x.1) := by
  have h := congrArg (fun y : OrdinaryV89.AffineRecords.Record k => y.2.2.1)
    (shiftAt_val A (i : ℤ) x.1)
  exact congrArg (fun ζ : OrdinaryV89.AffineRecords.Phases k =>
    centreValue μ j (ζ j : ℂ) (shiftedProjectedReading A j (i : ℤ) x.1)) h

private theorem base_error (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A 1 B P J ν)
    (x : Sample k Aux) (i : Fin (P * J).val) :
    ‖cubeArrays (centrePrediction μ hμ D) (by omega) (D.context.message x) x i -
      markedDensity μ hμ D x i‖ ≤
      ((k + 1 : ℕ) : ℝ) ^ (k + 1) * discrepancy D x i := by
  let j : Fin k := ⟨0, by omega⟩
  apply (density_bound k P _ _ _ _ (fun t =>
    (centrePrediction μ hμ D).decode_bounded _ _ _ _)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ‖word (centrePrediction μ hμ D) x j i -
    CentredSpec.projectedReading A μ j (shiftAt A i.val x.1)‖ ≤ _
  rw [shifted_centre]
  have he : word (centrePrediction μ hμ D) x j i -
      centreValue μ j (x.1.val.2.2.1 j : ℂ) (shiftedProjectedReading A j i.val x.1) =
      (word D x j i - shiftedProjectedReading A j i.val x.1) / 2 := by
    change centreValue μ j _ (word D x j i) - centreValue μ j _ _ = _
    simp only [centreValue, j, ite_true]
    ring
  rw [he, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_self (norm_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
  exact Finset.single_le_sum (fun j _ =>
    norm_nonneg (word D x j i - shiftedProjectedReading A j i.val x.1)) (Finset.mem_univ j)

private theorem marked_bound (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (D : VectorPrediction A 1 B P J ν)
    (x : Sample k Aux) :
    ‖smallRowMean (B := B) (A.prefixModel.z x.1)
        (cubeArrays (centrePrediction μ hμ D) (by omega) (D.context.message x) x) -
      markedMean μ hμ D x‖ ≤
      ((k + 1 : ℕ) : ℝ) ^ (k + 1) *
        primeMean ℝ (smallPrimes B P) (fun r =>
          rowMean ℝ P J r (A.prefixModel.z x.1) (discrepancy D x)) := by
  simp only [markedMean, CentredMarkSpec.markedMean, smallRowMean, primeMean]
  simpa only [norm_div, norm_one, Complex.norm_natCast] using
    norm_weighted_sub_le (smallPrimes B P) (1 / ((smallPrimes B P).card : ℂ))
      (fun r => rowMean ℂ P J r (A.prefixModel.z x.1)
        (cubeArrays (centrePrediction μ hμ D) (by omega) (D.context.message x) x))
      (fun r => rowMean ℂ P J r (A.prefixModel.z x.1) (markedDensity μ hμ D x))
      (fun r => rowMean ℝ P J r (A.prefixModel.z x.1) (discrepancy D x))
      (((k + 1 : ℕ) : ℝ) ^ (k + 1)) (fun r _ => by
        let : NeZero r.val := ⟨r.property.ne_zero⟩
        simpa only [rowMean, rowAverage, norm_div, Complex.norm_natCast] using
          norm_weighted_sub_le
            (rowIndices (P * J).val r.val (A.prefixModel.z x.1))
            ((r.val : ℂ) / ((P * J).val : ℂ)) _ _ (discrepancy D x) _
            (fun i _ => base_error μ hμ D x i))

private theorem markedDensity_integrable (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (D : VectorPrediction A 1 B P J ν) (i : Fin (P * J).val) :
    Integrable (fun x => markedDensity μ hμ D x i) (law A P ν) := by
  let j : Fin k := ⟨0, by omega⟩
  let z (x : Sample k Aux) := CentredSpec.projectedReading A μ j (shiftAt A i.val x.1)
  let C := centrePrediction μ hμ D
  let bj := (blockSlots P J).symm i
  let T := NullMeasurableSpace (Sample k Aux) (law A P ν)
  obtain ⟨hz, hb⟩ := projected_measurable_bound D j i.val
  have hζ : Measurable (fun x : Sample k Aux => (x.1.val.2.2.1 j : ℂ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_subtype_coe.comp measurable_fst)))))
  have hzc : AEMeasurable z (law A P ν) := by
    simp_rw [z, shifted_centre, centreValue, show j.val = 0 by rfl, ite_true]
    exact (hz.sub (measurable_const.mul hζ).aemeasurable).div_const _
  have hm : Measurable (fun x : T => baseDensity k P (firstBlock C (by omega) x bj.1) bj.2
      (z x)) :=
    density_measurable k P _ _ _ (fun _ => OrdinaryV89.AffinePrediction.word_measurable C _ _)
      hzc.nullMeasurable
  refine sample_integrable D.context _ (((k + 1 : ℕ) : ℝ) ^ (k + 1))
    (show NullMeasurable _ (law A P ν) from hm).aemeasurable ?_
  filter_upwards [hb] with x hx
  have hz1 : ‖z x‖ ≤ 1 := by
    change ‖CentredSpec.projectedReading A μ j (shiftAt A i.val x.1)‖ ≤ 1
    rw [shifted_centre]
    simp only [centreValue, j, ite_true, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one]
    linarith
  change ‖baseDensity k P (firstBlock C (by omega) x bj.1) bj.2 (z x)‖ ≤ _
  simpa only [density_zero, sub_zero] using
    (density_bound k P (firstBlock C (by omega) x bj.1) bj.2 (z x) 0
      (fun _ => C.decode_bounded _ _ _ _)).trans
      (mul_le_of_le_one_right (by positivity) (by simpa using hz1))

private theorem blockMoment_eq_integral (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (D : VectorPrediction A 1 B P J ν) :
    (CentredSpec.blockMoment μ hμ D (2 ^ k) : ℂ) =
      ∫ x, blockPowerMean (centrePrediction μ hμ D) (by omega) x ∂law A P ν := by
  unfold CentredSpec.blockMoment OrdinaryV89.AffineLargeBlocksSpec.blockMoment
  rw [← integral_complex_ofReal]
  congr 1
  funext x
  simp [blockPowerMean, LocalUniformity.finiteAverage, Finset.expect,
    NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast, div_eq_inv_mul]

open OrdinaryV89.AffinePhaseAverageSpec (Arrays primeFamily)

set_option maxHeartbeats 800000 in
theorem centred_mark : @centredMarkStatement := by
  intro k hk A μ hμ B P J D h
  obtain ⟨hB, hP, hJ, herr, M, hsupport, hrate⟩ := h
  let C n := centrePrediction μ hμ (D n).vector
  let hpos : 0 < k := by omega
  let S : ℕ → Type := fun n => Sample k (D n).Aux
  let F (n) (x : S n) := cubeArrays (C n) hpos ((C n).context.message x) x
  let Z (n) (x : S n) := A.prefixModel.z x.1
  let L n := law A (P n) (D n).auxiliaryLaw
  let K : ℝ := ((k + 1 : ℕ) : ℝ) ^ (k + 1)
  let AF : ∀ n, Arrays (C n).context (J n) := fun n =>
    ⟨fun m x _ i => cubeArrays (C n) hpos m x i, fun m _ i => (cube_array (C n) hpos).1 m i⟩
  have hphase := OrdinaryV89.AffinePhaseAverage.phaseAverage A 1 B hB
    (fun n => (D n).Aux) P J (fun n => (D n).auxiliaryLaw)
    (fun n => (C n).context) AF M hP hJ hsupport hrate
    ⟨K, fun n => ae_of_all _ fun x _ i => (cube_array (C n) hpos).2.1 _ x i⟩ false
  let R n := ∫ x : S n, smallRowMean (B := B) (Z n x) (F n x) ∂L n
  let I n := ∫ x : S n, intervalMean ℂ (P n) (J n) (F n x) ∂L n
  let G n := ∫ x : S n, markedMean μ hμ (D n).vector x ∂L n
  let E (n) (x : S n) := primeMean ℝ (smallPrimes B (P n)) (fun r =>
    rowMean ℝ (P n) (J n) r (Z n x) (discrepancy (D n).vector x))
  have hR (n) : Integrable (fun x : S n => smallRowMean (B := B) (Z n x) (F n x)) (L n) :=
    prime_rows_integrable ℂ _ _ (array_integrable (C n) hpos)
  have hI (n) : Integrable (fun x : S n => intervalMean ℂ (P n) (J n) (F n x)) (L n) :=
    (integrable_finsetSum Finset.univ fun i _ => array_integrable (C n) hpos i).const_mul _
  have hG (n) : Integrable (fun x : S n => markedMean μ hμ (D n).vector x) (L n) :=
    prime_rows_integrable ℂ _ _ (markedDensity_integrable μ hμ (D n).vector)
  have hE (n) : Integrable (E n) (L n) :=
    prime_rows_integrable ℝ _ _ (discrepancy_integrable (D n).vector)
  have hRI : Tendsto (fun n => R n - I n) atTop (𝓝 0) := by
    obtain ⟨c, hc, hcard⟩ := prime_card_lower (B := B) (by have := hB.1; omega) false
    apply squeeze_zero_norm' _ hphase
    filter_upwards [hP.eventually hcard, tendsto_atTop.mp (scale_tendsto P hP) 1] with n hn hs
    have hc' : 0 < (smallPrimes B (P n)).card := by
      have h := hn (P n) rfl
      change _ ≤ ((smallPrimes B (P n)).card : ℝ) at h
      exact_mod_cast (mul_pos hc (show 0 < _ by linarith only [hs])).trans_le h
    have hne : ((smallPrimes B (P n)).card : ℂ) ≠ 0 := by exact_mod_cast hc'.ne'
    dsimp only [R, I]
    rw [← integral_sub (hR n) (hI n)]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    unfold OrdinaryV89.AffinePhaseAverageSpec.error
    congr 1
    funext x
    simp only [primeFamily, Bool.false_eq_true, ite_false, AF, F, Z, smallRowMean,
      primeMean, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
  have hRG : Tendsto (fun n => R n - G n) atTop (𝓝 0) := by
    have he : Tendsto (fun n => K * combinedError (D n).vector) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K)).mul herr
    apply squeeze_zero_norm _ he
    intro n
    dsimp only [R, G]
    rw [← integral_sub (hR n) (hG n)]
    refine (norm_integral_le_of_norm_le ((hE n).const_mul K)
      (ae_of_all _ (marked_bound μ hμ (D n).vector))).trans ?_
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold combinedError
    apply le_add_of_nonneg_left
    exact integral_nonneg fun x => smallRow_nonneg _ _ _ fun i =>
      Finset.sum_nonneg fun j _ => norm_nonneg _
  have hmoment n : I n = (CentredSpec.blockMoment μ hμ (D n).vector (2 ^ k) : ℂ) := by
    rw [blockMoment_eq_integral]
    exact integral_congr_ae (ae_of_all _ ((cube_array (C n) hpos).2.2))
  simpa only [sub_zero, sub_sub_sub_cancel_left, hmoment, G] using hRG.sub hRI

end
end ShiftLimits.Mixing.CentredMark
