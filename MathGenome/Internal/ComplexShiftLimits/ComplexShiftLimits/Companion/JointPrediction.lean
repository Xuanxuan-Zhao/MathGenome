import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.JointPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayResponse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePublic
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal ENNReal

namespace ComplexShiftLimits.Companion.JointPrediction

open OrdinaryV89
open OrdinaryV89.AffineRecords (PositiveRecord Factors)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffinePredictionSpec
open OrdinaryV89.AffinePublicSpec (Prediction)
open ArrayProjectionSpec (projectedReading)

open private measurable_select_finite label label_separation decodeVector
  prime_rows_estimate prime_rows_nonneg from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePublic
open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

noncomputable section

variable {k : ℕ} {v : Factors k} {A : Model v}

/-- Encode the entire tuple by one real letter. A nearest-letter decoder makes
an error in the letter only at real prediction distance at least half the gap. -/
private theorem quantize (e : K ≃ᵐ Circle) (A : Model v) {ε : ℝ} (hε : 0 < ε) :
    ∃ (O : AffineRecordCodeSpec.Observable A) (g : ℝ → Fin k → ℂ) (σ : ℝ),
      0 < σ ∧ (∀ j, Measurable (fun t => g t j)) ∧ (∀ t j, ‖g t j‖ ≤ 1) ∧
      ∀ᵐ y ∂AffineFieldsSpec.reference A, ∀ t j,
        ‖g t j - projectedReading e A j y‖ ≤ ε + (4 / σ) * |O.V y - t| := by
  classical
  let U := Metric.closedBall (0 : ℂ) 1
  let δ : ℝ≥0 := ⟨ε, hε.le⟩
  obtain ⟨C, hCU, hCfin, hC⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := δ)
      (fun h => hε.ne' (congrArg NNReal.toReal h)) (isCompact_closedBall (0 : ℂ) 1)
  let : Fintype C := hCfin.fintype
  let : Nonempty C := (hC.nonempty (show U.Nonempty from ⟨0, by simp [U]⟩)).to_subtype
  let T := Fin k → C
  let m := Fintype.card T
  let numbering : T ≃ Fin m := Fintype.equivFin T
  let : Nonempty (Fin m) := numbering.symm.nonempty
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fintype.card_pos (α := T))
  let c (a : Fin m) (j : Fin k) : ℂ := (numbering.symm a j).val
  have hc (a : Fin m) (j : Fin k) : ‖c a j‖ ≤ 1 := by
    simpa [U, Metric.mem_closedBall, dist_zero_right] using hCU (numbering.symm a j).property
  let : MeasurableSpace (PositiveRecord k) := AffineFieldsSpec.testField A
  let Z := projectedReading e A
  let Z' (j : Fin k) (y : PositiveRecord k) := if ‖Z j y‖ ≤ 1 then Z j y else 0
  have hZm (j : Fin k) : Measurable (Z' j) := by
    have hz : Measurable (Z j) := (ArrayResponse.projectedReading_properties e A j).1
    exact hz.ite (measurableSet_le hz.norm measurable_const) measurable_const
  have hZb (j : Fin k) (y : PositiveRecord k) : ‖Z' j y‖ ≤ 1 := by
    unfold Z'
    split
    · assumption
    · simp
  obtain ⟨code, hcode, hcode_spec⟩ := measurable_select_finite
    (fun y a => ∀ j, ‖c a j - Z' j y‖ ≤ ε) (fun a => by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (measurable_const.sub (hZm j)).norm measurable_const)
  have happrox (y : PositiveRecord k) : ∀ j, ‖c (code y) j - Z' j y‖ ≤ ε := by
    apply hcode_spec
    have hcover (j : Fin k) : ∃ x : C, ‖x.val - Z' j y‖ ≤ ε := by
      obtain ⟨x, hx, hd⟩ := hC (show Z' j y ∈ U by
        simpa [U, Metric.mem_closedBall, dist_zero_right] using hZb j y)
      refine ⟨⟨x, hx⟩, ?_⟩
      change edist (Z' j y) x ≤ (δ : ℝ≥0∞) at hd
      have hd' := ENNReal.toReal_mono (ENNReal.coe_ne_top (r := δ)) hd
      rw [edist_dist, ENNReal.coe_toReal, ENNReal.toReal_ofReal dist_nonneg] at hd'
      change dist (Z' j y) x ≤ ε at hd'
      simpa only [dist_comm (Z' j y) x, dist_eq_norm] using hd'
    choose f hf using hcover
    exact ⟨numbering f, fun j => by simpa [c] using hf j⟩
  let O : AffineRecordCodeSpec.Observable A :=
    { V := label ∘ code
      measurable_V := (measurable_of_countable label).comp hcode
      finite_range := (Set.finite_range (label (m := m))).subset (range_comp_subset_range _ _)
      abs_le_one := fun y => by
        change |label (code y)| ≤ 1
        rw [label, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le)]
        exact (div_le_one hm).2 (Nat.cast_le.mpr (code y).isLt.le) }
  obtain ⟨nearest, hnearest, hnearest_spec⟩ := measurable_select_finite
    (fun (t : ℝ) (a : Fin m) => ∀ b : Fin m, |t - label a| ≤ |t - label b|)
    (fun a => by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun b => measurableSet_le
        (measurable_id.sub_const (label a)).abs (measurable_id.sub_const (label b)).abs)
  have hmin (t : ℝ) (b : Fin m) : |t - label (nearest t)| ≤ |t - label b| := by
    apply hnearest_spec t _ b
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin m => |t - label a|) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  refine ⟨O, fun t j => c (nearest t) j, 1 / m, one_div_pos.mpr hm,
    fun j => (measurable_of_countable (fun a => c a j)).comp hnearest, fun t j => hc _ _, ?_⟩
  have hZ : ∀ᵐ y ∂AffineFieldsSpec.reference A, ∀ j, ‖Z j y‖ ≤ 1 :=
    ae_all_iff.2 fun j => (ArrayResponse.projectedReading_properties e A j).2.1
  filter_upwards [hZ] with y hy t j
  change ‖c (nearest t) j - Z j y‖ ≤ ε + (4 / (1 / (m : ℝ))) * |label (code y) - t|
  by_cases ht : nearest t = code y
  · rw [ht]
    exact (show ‖c (code y) j - Z j y‖ ≤ ε by simpa [Z', hy j] using happrox y j).trans
      (le_add_of_nonneg_right (by positivity))
  · have hs := label_separation (nearest t) (code y) ht
    have htri := abs_sub_le (label (nearest t)) t (label (code y))
    have hnear := hmin t (code y)
    rw [abs_sub_comm (label (nearest t)) t, abs_sub_comm t (label (code y))] at htri
    rw [abs_sub_comm t (label (code y))] at hnear
    have herr : 1 / (m : ℝ) ≤ 2 * |label (code y) - t| := by linarith
    have hb : (2 : ℝ) ≤ (4 / (1 / (m : ℝ))) * |label (code y) - t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (one_div_pos.mpr hm)]
      linarith
    exact (norm_sub_le _ _).trans (by linarith [hc (nearest t) j, hy j])

/-- The pointwise decoding bound passes to both normalized row means. -/
private theorem decodeError (e : K ≃ᵐ Circle) {d₀ P J : ℕ+} {B : ℕ}
    (S : AffineScalarPredictionSpec.ScalarPrediction A d₀ B P J)
    (O : AffineRecordCodeSpec.Observable A)
    (g : ℝ → Fin k → ℂ) (hg : ∀ j, Measurable (fun t => g t j))
    (hbound : ∀ t j, ‖g t j‖ ≤ 1) {ε σ : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ᵐ y ∂AffineFieldsSpec.reference A, ∀ t j,
      ‖g t j - projectedReading e A j y‖ ≤ ε + (4 / σ) * |O.V y - t|) :
    let D := decodeVector S g hg hbound
    0 ≤ TwoScaleDataSpec.combinedError e D ∧
    TwoScaleDataSpec.combinedError e D ≤ 2 * (k : ℝ) * ε +
      ((k : ℝ) * (4 / σ)) * AffineScalarPredictionSpec.combinedError O S := by
  classical
  let D := decodeVector S g hg hbound
  let μ := law A P S.auxiliaryLaw
  let z (x : Sample k S.Aux) := A.prefixModel.z x.1
  let s (i : Fin (P * J).val) (x : Sample k S.Aux) := S.decode (S.context.message x) x i
  let T (i : Fin (P * J).val) (x : Sample k S.Aux) := AffineFieldsSpec.shiftAt A i.val x.1
  let H (x : Sample k S.Aux) (i : Fin (P * J).val) := |O.V (T i x) - s i x|
  let F := TwoScaleDataSpec.discrepancy e D
  have hfst := AffinePrediction.law_fst S.context
  let : IsProbabilityMeasure S.auxiliaryLaw := S.context.auxiliary_probability
  let : IsProbabilityMeasure (A.prefixModel.M (cutoff P)) := A.prefixModel.probability _
  let : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((A.prefixModel.M (cutoff P)).prod S.auxiliaryLaw)
    infer_instance
  have hz : MeasurePreserving z μ ProfiniteInt.haar :=
    (show MeasurePreserving A.prefixModel.z (A.prefixModel.M (cutoff P)) ProfiniteInt.haar from
      ⟨A.prefixModel.measurable_z, haar_map A.prefixModel.toPrefixData (cutoff P)⟩).comp hfst
  have hac : A.prefixModel.M (cutoff P) ≪ AffineFieldsSpec.reference A := by
    rw [(AffineReference.prefix_density A (cutoff P)).2.2.1]
    exact withDensity_absolutelyContinuous _ _
  have hT (i : Fin (P * J).val) :
      QuasiMeasurePreserving (T i) μ (AffineFieldsSpec.reference A) :=
    (AffineReference.shift_nonsingular A (i.val : ℤ)).quasiMeasurePreserving.comp
      ⟨hfst.measurable, hfst.map_eq.symm ▸ hac⟩
  have hs (i : Fin (P * J).val) : AEMeasurable (s i) μ := by
    apply NullMeasurable.aemeasurable (μ := μ)
    let _ : MeasurableSpace (Sample k S.Aux) := completedSpace A P S.auxiliaryLaw
    have hdecode : Measurable (fun p : Sample k S.Aux × Fin S.context.messageCount.val =>
        S.decode p.2 p.1 i) :=
      measurable_from_prod_countable_left fun m =>
        (S.decode_measurable m i).mono S.context.background_le le_rfl
    exact hdecode.comp (measurable_id.prodMk S.context.message_measurable)
  have shifted_measurable {E : Type} [MeasurableSpace E]
      [MeasurableSpace.CountablyGenerated E] {f : PositiveRecord k → E}
      (hf : Measurable[AffineFieldsSpec.testField A] f) (i : Fin (P * J).val) :
      AEMeasurable (f ∘ T i) μ := by
    have hnull : NullMeasurable f (AffineFieldsSpec.reference A) :=
      hf.mono (AffineFields.testField_le_completedSpace A) le_rfl
    exact (hnull.comp_quasiMeasurePreserving (hT i)).aemeasurable
  have hHi (i : Fin (P * J).val) : Integrable (fun x => H x i) μ := by
    have hmeas : AEMeasurable (fun x => H x i) μ :=
      ((shifted_measurable O.measurable_V i).sub (hs i)).abs
    refine Integrable.of_bound hmeas.aestronglyMeasurable 2 (ae_of_all _ fun x => ?_)
    change ‖|O.V (T i x) - s i x|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans
      (by linarith [O.abs_le_one (T i x), S.decode_bounded (S.context.message x) x i])
  have hFi (i : Fin (P * J).val) : Integrable (fun x => F x i) μ := by
    apply integrable_finsetSum
    intro j _
    have hZ := ArrayResponse.projectedReading_properties e A j
    have hZi : Integrable (projectedReading e A j ∘ T i) μ :=
      Integrable.of_bound (shifted_measurable hZ.1 i).aestronglyMeasurable 1 ((hT i).ae hZ.2.1)
    have hg' : Integrable (fun x => g (s i x) j) μ :=
      Integrable.of_bound ((hg j).comp_aemeasurable (hs i)).aestronglyMeasurable 1
        (ae_of_all _ fun x => hbound (s i x) j)
    exact (hg'.sub hZi).norm
  have hpoint : ∀ᵐ x ∂μ, ∀ i, F x i ≤ (k : ℝ) * ε + ((k : ℝ) * (4 / σ)) * H x i := by
    apply ae_all_iff.2
    intro i
    filter_upwards [(hT i).ae happrox] with x hx
    change (∑ j : Fin k, ‖g (s i x) j - projectedReading e A j (T i x)‖) ≤ _
    calc
      _ ≤ ∑ _j : Fin k, (ε + (4 / σ) * H x i) :=
        Finset.sum_le_sum fun j _ => hx (s i x) j
      _ = _ := by simp [nsmul_eq_mul]; ring
  have estimate (V : Finset Nat.Primes) :=
    prime_rows_estimate hz P J V hFi hHi ((k : ℝ) * ε) ((k : ℝ) * (4 / σ))
      (mul_nonneg (Nat.cast_nonneg _) hε) hpoint
  have nonneg (V : Finset Nat.Primes) :=
    prime_rows_nonneg μ z P J V F (fun x i => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  change 0 ≤ TwoScaleDataSpec.combinedError e D ∧ _
  constructor
  · exact add_nonneg (nonneg _) (nonneg _)
  · have h := add_le_add (estimate (largePrimes P)) (estimate (smallPrimes B P))
    unfold AffineScalarPredictionSpec.combinedError TwoScaleDataSpec.combinedError
    change _ ≤ 2 * (k : ℝ) * ε + ((k : ℝ) * (4 / σ)) *
      ((∫ x, primeMean ℝ (largePrimes P) (fun q => rowMean ℝ P J q (z x) (H x)) ∂μ) +
       (∫ x, primeMean ℝ (smallPrimes B P) (fun r => rowMean ℝ P J r (z x) (H x)) ∂μ))
    convert h using 1
    ring

theorem jointPrediction : JointPredictionSpec.jointPredictionStatement := by
  classical
  intro k v e A d₀ B hB
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hex (n : ℕ) :
      ∃ (P J : ℕ+) (D : Prediction A d₀ B P J),
        n ≤ P.val ∧ n ≤ J.val ∧ |messageRate D.vector.context| ≤ ε n ∧
        0 ≤ TwoScaleDataSpec.combinedError e D.vector ∧
        TwoScaleDataSpec.combinedError e D.vector ≤ (6 * (k : ℝ)) * ε n := by
    obtain ⟨O, g, σ, hσ, hg, hbound, happrox⟩ := quantize e A (hε n)
    obtain ⟨N, P₀, P, J, S, c, C, K, hc, hC, hK, hdata, hN, hP, hJ, hlength, hrate, herr⟩ :=
      AffineScalarPrediction.scalarPrediction O d₀ B hB
    have hlarge := (hP.eventually_ge_atTop n).and (hJ.eventually_ge_atTop n)
    have hrate' : ∀ᶠ i in atTop, |messageRate (S i).context| < ε n :=
      (hrate.abs).eventually_lt_const (by simpa using hε n)
    have herr' := herr.eventually_lt_const (mul_pos hσ (hε n))
    obtain ⟨i, ⟨hp, hj⟩, hr, he⟩ := ((hlarge.and (hrate'.and herr')).exists)
    let W : Prediction A d₀ B (P i) (J i) :=
      { Aux := (S i).Aux, auxiliarySpace := (S i).auxiliarySpace
        auxiliaryLaw := (S i).auxiliaryLaw, vector := decodeVector (S i) g hg hbound }
    have hD := decodeError e (S i) O g hg hbound (hε n).le happrox
    refine ⟨P i, J i, W, hp, hj, hr.le, hD.1, hD.2.trans ?_⟩
    calc
      _ ≤ 2 * (k : ℝ) * ε n + ((k : ℝ) * (4 / σ)) * (σ * ε n) :=
        add_le_add_right (mul_le_mul_of_nonneg_left he.le
          (show 0 ≤ (k : ℝ) * (4 / σ) by positivity)) _
      _ = _ := by field_simp; ring
  choose P J D hP hJ hrate hnonneg herr using hex
  let M (n : ℕ) := (D n).vector.context.messageCount
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨P, J, D, M, hB, tendsto_atTop_mono hP tendsto_id,
    tendsto_atTop_mono hJ tendsto_id, ?_, ?_, ?_⟩
  · intro n
    exact ae_of_all _ fun x => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  · apply squeeze_zero_norm (fun n => ?_) hεlim
    change ‖messageRate (D n).vector.context‖ ≤ ε n
    simpa only [Real.norm_eq_abs] using hrate n
  · exact squeeze_zero hnonneg herr (by simpa using tendsto_const_nhds.mul hεlim)

end
end ComplexShiftLimits.Companion.JointPrediction
