import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePublic
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineScalarPrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReference
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineScalarPrediction
open Filter MeasureTheory Set
open scoped Topology BigOperators NNReal ENNReal

namespace OrdinaryV89.AffinePublic

open AffineRecords AffineModelSpec AffinePredictionSpec
open AffinePublicSpec
open private haar_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

noncomputable section

private theorem measurable_select_finite {X T : Type} [MeasurableSpace X]
    [Fintype T] [Nonempty T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (R : X → T → Prop) (hR : ∀ t, MeasurableSet {x | R x t}) :
    ∃ f : X → T, Measurable f ∧ ∀ x, (∃ t, R x t) → R x (f x) := by
  classical
  let S (x : X) := Finset.univ.filter (R x)
  let pick (s : Finset T) : T :=
    if h : s.Nonempty then h.choose else Classical.choice ‹Nonempty T›
  have hS : Measurable S := by
    refine measurable_finset_iff.2 fun t => ?_
    apply measurableSet_setOfPred.mp
    simpa [S] using hR t
  refine ⟨pick ∘ S, (measurable_of_countable pick).comp hS, ?_⟩
  intro x hx
  have hs : (S x).Nonempty := by simpa [S, Finset.Nonempty] using hx
  have hm : pick (S x) ∈ S x := by simpa [pick, hs] using hs.choose_spec
  simpa [S] using hm

private def label {m : ℕ} (a : Fin m) : ℝ := (a.val : ℝ) / m

private theorem label_separation {m : ℕ} (a b : Fin m) (hab : a ≠ b) :
    (1 : ℝ) / m ≤ |label a - label b| := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rw [label, label, ← sub_div, abs_div, abs_of_pos hm, div_le_div_iff_of_pos_right hm]
  rcases lt_or_gt_of_ne hab' with h | h
  · have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (neg_le_abs _).trans' (by linarith)
  · have h' : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact (le_abs_self _).trans' (by linarith)

private theorem vector_quantization {k : ℕ} {v : Factors k} (A : Model v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (O : AffineRecordCodeSpec.Observable A) (g : ℝ → Fin k → ℂ) (σ : ℝ),
      0 < σ ∧ (∀ j, Measurable (fun t => g t j)) ∧ (∀ t j, ‖g t j‖ ≤ 1) ∧
      ∀ᵐ y ∂AffineFieldsSpec.reference A, ∀ t j,
        ‖g t j - AffineFieldsSpec.projectedReading A j y‖ ≤
          ε + (4 / σ) * |O.V y - t| := by
  classical
  let Z := AffineFieldsSpec.projectedReading A
  let U := Metric.closedBall (0 : ℂ) 1
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  obtain ⟨C, hCU, hCfin, hC⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := e)
      (fun h => hε.ne' (congrArg NNReal.toReal h)) (isCompact_closedBall (0 : ℂ) 1)
  have hCne := hC.nonempty (show U.Nonempty from ⟨0, by simp [U]⟩)
  let : Fintype C := hCfin.fintype
  let : Nonempty C := hCne.to_subtype
  let T := Fin k → C
  let m := Fintype.card T
  let equiv : T ≃ Fin m := Fintype.equivFin T
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Fintype.card_pos (α := T))
  let c (a : Fin m) (j : Fin k) : ℂ := (equiv.symm a j).val
  have hc (a : Fin m) (j : Fin k) : ‖c a j‖ ≤ 1 := by
    simpa [U, Metric.mem_closedBall, dist_zero_right] using hCU (equiv.symm a j).property
  let : Nonempty (Fin m) := equiv.symm.nonempty
  let : MeasurableSpace (PositiveRecord k) := AffineFieldsSpec.testField A
  obtain ⟨code, hcode, hcode_spec⟩ := measurable_select_finite
    (fun y a => ∀ j, ‖c a j - Z j y‖ ≤ ε) (fun a => by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (measurable_const.sub (AffineReference.projectedReading_properties A j).1).norm
        measurable_const)
  let O : AffineRecordCodeSpec.Observable A :=
    { V := fun y => label (code y)
      measurable_V := (measurable_of_countable label).comp hcode
      finite_range := (Set.finite_range (label (m := m))).subset
        (by rintro y ⟨x, rfl⟩; exact ⟨code x, rfl⟩)
      abs_le_one := fun y => by
        rw [label, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hm.le)]
        exact (div_le_one hm).2 (Nat.cast_le.mpr (code y).isLt.le) }
  obtain ⟨nearest, hnearest, hnearest_spec⟩ := measurable_select_finite
    (fun (t : ℝ) (a : Fin m) => ∀ b : Fin m, |t - label a| ≤ |t - label b|)
    (fun a => by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun b => measurableSet_le
        (continuous_abs.measurable.comp (measurable_id.sub_const (label a)))
        (continuous_abs.measurable.comp (measurable_id.sub_const (label b))))
  have hmin (t : ℝ) (b : Fin m) : |t - label (nearest t)| ≤ |t - label b| := by
    apply hnearest_spec t _ b
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
      (fun a : Fin m => |t - label a|) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  refine ⟨O, fun t j => c (nearest t) j, 1 / m, one_div_pos.mpr hm,
    fun j => (measurable_of_countable (fun a => c a j)).comp hnearest, fun t j => hc _ _, ?_⟩
  have hZ : ∀ᵐ y ∂AffineFieldsSpec.reference A, ∀ j, ‖Z j y‖ ≤ 1 :=
    ae_all_iff.2 fun j => (AffineReference.projectedReading_properties A j).2.1
  filter_upwards [hZ] with y hy
  have happrox : ∀ j, ‖c (code y) j - Z j y‖ ≤ ε := by
    apply hcode_spec
    have hcover (j : Fin k) : ∃ x : C, ‖x.val - Z j y‖ ≤ ε := by
      obtain ⟨x, hx, hd⟩ := hC (show Z j y ∈ U by
        simpa [U, Metric.mem_closedBall, dist_zero_right] using hy j)
      refine ⟨⟨x, hx⟩, ?_⟩
      change edist (Z j y) x ≤ (e : ℝ≥0∞) at hd
      rw [edist_dist] at hd
      have hd' := ENNReal.toReal_mono (ENNReal.coe_ne_top (r := e)) hd
      rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal dist_nonneg] at hd'
      change dist (Z j y) x ≤ ε at hd'
      simpa only [dist_comm (Z j y) x, dist_eq_norm] using hd'
    choose f hf using hcover
    exact ⟨equiv f, fun j => by simpa [c] using hf j⟩
  intro t j
  change ‖c (nearest t) j - Z j y‖ ≤ ε + (4 / (1 / (m : ℝ))) * |label (code y) - t|
  by_cases ht : nearest t = code y
  · rw [ht]
    exact (happrox j).trans (le_add_of_nonneg_right (by positivity))
  · have hs := label_separation (nearest t) (code y) ht
    have htri := abs_sub_le (label (nearest t)) t (label (code y))
    rw [abs_sub_comm (label (nearest t)) t] at htri
    have herr : 1 / (m : ℝ) ≤ 2 * |label (code y) - t| := by
      have h := hmin t (code y)
      rw [abs_sub_comm t (label (code y))] at h htri
      linarith
    have hb : (2 : ℝ) ≤ (4 / (1 / (m : ℝ))) * |label (code y) - t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (one_div_pos.mpr hm)]
      linarith
    exact (norm_sub_le _ _).trans (by linarith [hc (nearest t) j, hy j])

private theorem integrable_row {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → ProfiniteInt} (hz : Measurable z)
    (P J : ℕ+) (p : Nat.Primes) {F : Ω → Fin (P * J).val → ℝ}
    (hF : ∀ i, Integrable (fun x => F x i) μ) :
    Integrable (fun x => rowMean ℝ P J p (z x) (F x)) μ := by
  classical
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let E (i : Fin (P * J).val) : Set Ω :=
    {x | ProfiniteInt.Divides p.val (z x + (i.val : ProfiniteInt))}
  have hE (i) : MeasurableSet (E i) := by
    change MeasurableSet ((fun x => ProfiniteInt.residue p.val (z x + (i.val : ProfiniteInt))) ⁻¹' {0})
    exact (ProfiniteInt.continuous_residue p.val).measurable.comp
      (hz.add measurable_const) (measurableSet_singleton _)
  have heq (x : Ω) : rowMean ℝ P J p (z x) (F x) =
      ((p.val : ℝ) / (P * J).val) * ∑ i : Fin (P * J).val, (E i).indicator (fun x => F x i) x := by
    simp only [rowMean, CodingRowsSpec.rowAverage, CodingRowsSpec.rowIndices,
      Finset.sum_filter, E, Set.indicator, Set.mem_ofPred_eq]
  simp_rw [heq]
  exact (integrable_finsetSum _ fun i _ => (hF i).indicator (hE i)).const_mul _

private theorem row_nonneg {P J : ℕ+} (p : Nat.Primes) (z : ProfiniteInt)
    {F : Fin (P * J).val → ℝ} (hF : ∀ i, 0 ≤ F i) :
    0 ≤ rowMean ℝ P J p z F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hF i)

private theorem prime_rows_estimate {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {z : Ω → ProfiniteInt} (hz : MeasurePreserving z μ ProfiniteInt.haar)
    (P J : ℕ+) (V : Finset Nat.Primes) {F H : Ω → Fin (P * J).val → ℝ}
    (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hH : ∀ i, Integrable (fun x => H x i) μ)
    (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ᵐ x ∂μ, ∀ i, F x i ≤ a + b * H x i) :
    (∫ x, primeMean ℝ V (fun p => rowMean ℝ P J p (z x) (F x)) ∂μ) ≤
      a + b * (∫ x, primeMean ℝ V (fun p => rowMean ℝ P J p (z x) (H x)) ∂μ) := by
  classical
  have hfold (G : Ω → Fin (P * J).val → ℝ)
      (hG : ∀ i, Integrable (fun x => G x i) μ) :
      (∫ x, primeMean ℝ V (fun p => rowMean ℝ P J p (z x) (G x)) ∂μ) =
        (1 / (V.card : ℝ)) * ∑ p ∈ V, ∫ x, rowMean ℝ P J p (z x) (G x) ∂μ := by
    simp only [primeMean, integral_const_mul,
      integral_finsetSum _ (fun p _ => integrable_row hz.measurable P J p hG)]
  rw [hfold F hF, hfold H hH]
  by_cases hV : V.Nonempty
  · have hp (p : Nat.Primes) :
        (∫ x, rowMean ℝ P J p (z x) (F x) ∂μ) ≤
          a + b * (∫ x, rowMean ℝ P J p (z x) (H x) ∂μ) := by
      let : NeZero (P * J).val := ⟨(P * J).property.ne'⟩
      let : NeZero p.val := ⟨p.property.ne_zero⟩
      have hOne : Integrable (fun x => rowMean ℝ P J p (z x) (fun _ => 1)) μ :=
        integrable_row hz.measurable P J p (fun _ => integrable_const _)
      have hmean : (∫ x, rowMean ℝ P J p (z x) (fun _ => 1) ∂μ) = 1 :=
        CodingRowLaws.rowMean μ z hz (P * J).val p.val
      calc
        _ ≤ ∫ x, a * rowMean ℝ P J p (z x) (fun _ => 1) +
            b * rowMean ℝ P J p (z x) (H x) ∂μ := by
          apply integral_mono_ae (integrable_row hz.measurable P J p hF)
            ((hOne.const_mul a).add ((integrable_row hz.measurable P J p hH).const_mul b))
          filter_upwards [h] with x hx
          have he : rowMean ℝ P J p (z x) (fun i => a + b * H x i) =
              a * rowMean ℝ P J p (z x) (fun _ => 1) +
                b * rowMean ℝ P J p (z x) (H x) := by
            simp only [rowMean, CodingRowsSpec.rowAverage, Finset.sum_add_distrib,
              ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
            ring
          change rowMean ℝ P J p (z x) (F x) ≤ a * rowMean ℝ P J p (z x) (fun _ => 1) +
            b * rowMean ℝ P J p (z x) (H x)
          rw [← he]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hx i) (by positivity)
        _ = _ := by
          rw [integral_add (hOne.const_mul a) ((integrable_row hz.measurable P J p hH).const_mul b),
            integral_const_mul, integral_const_mul, hmean, mul_one]
    calc
      _ ≤ (1 / (V.card : ℝ)) *
          ∑ p ∈ V, (a + b * (∫ x, rowMean ℝ P J p (z x) (H x) ∂μ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hp p) (by positivity)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        have hc : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_ne_zero
        field_simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp hV, ha]

private theorem prime_rows_nonneg {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ProfiniteInt) (P J : ℕ+) (V : Finset Nat.Primes)
    (F : Ω → Fin (P * J).val → ℝ) (hF : ∀ x i, 0 ≤ F x i) :
    0 ≤ ∫ x, primeMean ℝ V (fun p => rowMean ℝ P J p (z x) (F x)) ∂μ :=
  integral_nonneg fun x => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun p _ => row_nonneg p (z x) (hF x))

private def decodeVector {k : ℕ} {v : Factors k} {A : Model v}
    {d₀ : ℕ+} {B : ℕ} {P J : ℕ+}
    (S : AffineScalarPredictionSpec.ScalarPrediction A d₀ B P J)
    (g : ℝ → Fin k → ℂ) (hg : ∀ j, Measurable (fun t => g t j))
    (hbound : ∀ t j, ‖g t j‖ ≤ 1) :
    VectorPrediction A d₀ B P J S.auxiliaryLaw where
  context := S.context
  decode := fun m x j i => g (S.decode m x i) j
  decode_measurable := fun m j i => (hg j).comp (S.decode_measurable m i)
  decode_bounded := fun m x j i => hbound (S.decode m x i) j

private theorem decode_error {k : ℕ} {v : Factors k} {A : Model v}
    {d₀ : ℕ+} {B : ℕ} {P J : ℕ+}
    (S : AffineScalarPredictionSpec.ScalarPrediction A d₀ B P J)
    (O : AffineRecordCodeSpec.Observable A)
    (g : ℝ → Fin k → ℂ) (hg : ∀ j, Measurable (fun t => g t j))
    (hbound : ∀ t j, ‖g t j‖ ≤ 1) {ε σ : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ᵐ y ∂AffineFieldsSpec.reference A, ∀ t j,
      ‖g t j - AffineFieldsSpec.projectedReading A j y‖ ≤ ε + (4 / σ) * |O.V y - t|) :
    let D := decodeVector S g hg hbound
    0 ≤ combinedError D ∧
    combinedError D ≤ 2 * (k : ℝ) * ε +
      ((k : ℝ) * (4 / σ)) * AffineScalarPredictionSpec.combinedError O S := by
  classical
  let D := decodeVector S g hg hbound
  let μ := law A P S.auxiliaryLaw
  let z (x : Sample k S.Aux) := A.prefixModel.z x.1
  let s (i : Fin (P * J).val) (x : Sample k S.Aux) := S.decode (S.context.message x) x i
  let T (i : Fin (P * J).val) (x : Sample k S.Aux) := AffineFieldsSpec.shiftAt A i.val x.1
  let H (x : Sample k S.Aux) (i : Fin (P * J).val) := |O.V (T i x) - s i x|
  let F := discrepancy D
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
  have hT (i) : QuasiMeasurePreserving (T i) μ (AffineFieldsSpec.reference A) :=
    (AffineReference.shift_nonsingular A (i.val : ℤ)).quasiMeasurePreserving.comp
      ⟨hfst.measurable, hfst.map_eq.symm ▸ hac⟩
  have hs (i) : Measurable[completedSpace A P S.auxiliaryLaw] (s i) := by
    let _ : MeasurableSpace (Sample k S.Aux) := completedSpace A P S.auxiliaryLaw
    have hdecode : Measurable (fun p : Sample k S.Aux × Fin S.context.messageCount.val =>
        S.decode p.2 p.1 i) :=
      measurable_from_prod_countable_left fun m =>
        (S.decode_measurable m i).mono S.context.background_le le_rfl
    exact hdecode.comp (measurable_id.prodMk S.context.message_measurable)
  have hs' (i) : AEMeasurable (s i) μ := NullMeasurable.aemeasurable (μ := μ) (hs i)
  have ho₀ : NullMeasurable O.V (AffineFieldsSpec.reference A) :=
    O.measurable_V.mono (AffineFields.testField_le_completedSpace A) le_rfl
  have ho (i) : AEMeasurable (O.V ∘ T i) μ :=
    NullMeasurable.aemeasurable (ho₀.comp_quasiMeasurePreserving (hT i))
  have hZi (i) (j : Fin k) :
      Integrable (AffineFieldsSpec.projectedReading A j ∘ T i) μ := by
    have hj := AffineReference.projectedReading_properties A j
    have hm₀ : NullMeasurable (AffineFieldsSpec.projectedReading A j)
        (AffineFieldsSpec.reference A) :=
      hj.1.mono (AffineFields.testField_le_completedSpace A) le_rfl
    have hm := NullMeasurable.aemeasurable (hm₀.comp_quasiMeasurePreserving (hT i))
    exact Integrable.of_bound hm.aestronglyMeasurable 1 ((hT i).ae hj.2.1)
  have hHi (i) : Integrable (fun x => H x i) μ := by
    apply Integrable.of_bound
      (continuous_abs.measurable.comp_aemeasurable ((ho i).sub (hs' i))).aestronglyMeasurable 2
    apply ae_of_all
    intro x
    change ‖|O.V (T i x) - s i x|‖ ≤ 2
    rw [Real.norm_eq_abs, abs_abs]
    have hsub := norm_sub_le (O.V (T i x)) (s i x)
    have hsum : |O.V (T i x)| + |s i x| ≤ 2 := by
      rw [← one_add_one_eq_two]
      exact add_le_add (O.abs_le_one (T i x)) (S.decode_bounded (S.context.message x) x i)
    exact (by simpa only [Real.norm_eq_abs] using hsub : _ ≤ _).trans hsum
  have hFi (i) : Integrable (fun x => F x i) μ := by
    apply integrable_finsetSum
    intro j _
    have hg' : Integrable (fun x => g (s i x) j) μ :=
      Integrable.of_bound ((hg j).comp_aemeasurable (hs' i)).aestronglyMeasurable 1
        (ae_of_all _ fun x => hbound (s i x) j)
    exact (hg'.sub (hZi i j)).norm
  have hpoint : ∀ᵐ x ∂μ, ∀ i, F x i ≤ (k : ℝ) * ε + ((k : ℝ) * (4 / σ)) * H x i := by
    apply ae_all_iff.2
    intro i
    filter_upwards [(hT i).ae happrox] with x hx
    change (∑ j : Fin k, ‖g (s i x) j - AffineFieldsSpec.projectedReading A j (T i x)‖) ≤ _
    calc
      _ ≤ ∑ _j : Fin k, (ε + (4 / σ) * H x i) :=
        Finset.sum_le_sum fun j _ => hx (s i x) j
      _ = _ := by simp [nsmul_eq_mul]; ring
  have estimate (V : Finset Nat.Primes) :=
    prime_rows_estimate hz P J V hFi hHi ((k : ℝ) * ε) ((k : ℝ) * (4 / σ))
      (mul_nonneg (Nat.cast_nonneg _) hε) hpoint
  have nonneg (V : Finset Nat.Primes) :=
    prime_rows_nonneg μ z P J V F (fun x i => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  change 0 ≤ combinedError D ∧ _
  constructor
  · exact add_nonneg (nonneg _) (nonneg _)
  · have hQ := estimate (largePrimes P)
    have hR := estimate (smallPrimes B P)
    unfold AffineScalarPredictionSpec.combinedError
    change (∫ x, primeMean ℝ (largePrimes P) (fun q => rowMean ℝ P J q (z x) (F x)) ∂μ) +
      (∫ x, primeMean ℝ (smallPrimes B P) (fun r => rowMean ℝ P J r (z x) (F x)) ∂μ) ≤
      2 * (k : ℝ) * ε + ((k : ℝ) * (4 / σ)) *
        ((∫ x, primeMean ℝ (largePrimes P) (fun q => rowMean ℝ P J q (z x) (H x)) ∂μ) +
         (∫ x, primeMean ℝ (smallPrimes B P) (fun r => rowMean ℝ P J r (z x) (H x)) ∂μ))
    linarith

/-- Simultaneous vector prediction conditional on the scalar prediction theorem. -/
theorem simultaneousVectorPrediction_conditional
    (scalarPrediction : AffineScalarPredictionSpec.scalarPredictionStatement) :
    simultaneousVectorPredictionStatement := by
  classical
  intro k v A d₀ B hB
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n) : 0 < ε n := by unfold ε; positivity
  have hchoose (n : ℕ) :
      ∃ (P J : ℕ+) (D : Prediction A d₀ B P J),
        n ≤ P.val ∧ n ≤ J.val ∧ |messageRate D.vector.context| ≤ ε n ∧
        0 ≤ combinedError D.vector ∧ combinedError D.vector ≤ (6 * (k : ℝ)) * ε n := by
    obtain ⟨O, g, σ, hσ, hg, hbound, happrox⟩ := vector_quantization A (ε n) (hε n)
    obtain ⟨N, P₀, P, J, S, c, C, K, hc, hC, hK, hdata, hN, hP, hJ, hlength, hrate, herr⟩ :=
      scalarPrediction O d₀ B hB
    have hlarge := (hP.eventually_ge_atTop n).and (hJ.eventually_ge_atTop n)
    have hrate' : ∀ᶠ i in atTop, |messageRate (S i).context| < ε n := by
      exact (hrate.abs).eventually_lt_const (by simpa using hε n)
    have herr' := herr.eventually_lt_const (mul_pos hσ (hε n))
    obtain ⟨i, ⟨hp, hj⟩, hr, he⟩ := ((hlarge.and (hrate'.and herr')).exists)
    let D := decodeVector (S i) g hg hbound
    let W : Prediction A d₀ B (P i) (J i) :=
      { Aux := (S i).Aux, auxiliarySpace := (S i).auxiliarySpace
        auxiliaryLaw := (S i).auxiliaryLaw, vector := D }
    have hD := decode_error (S i) O g hg hbound (hε n).le happrox
    refine ⟨P i, J i, W, hp, hj, hr.le, hD.1, hD.2.trans ?_⟩
    calc
      _ ≤ 2 * (k : ℝ) * ε n + ((k : ℝ) * (4 / σ)) * (σ * ε n) :=
        add_le_add_right (mul_le_mul_of_nonneg_left he.le
          (show 0 ≤ (k : ℝ) * (4 / σ) by positivity)) _
      _ = _ := by field_simp; ring
  choose P J D hP hJ hrate hnonneg herr using hchoose
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨P, J, D, tendsto_atTop_mono hP tendsto_id, tendsto_atTop_mono hJ tendsto_id, ?_, ?_⟩
  · apply squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hrate n) hεlim
  · exact squeeze_zero hnonneg herr (by simpa using tendsto_const_nhds.mul hεlim)

end
end OrdinaryV89.AffinePublic

theorem _root_.«OrdinaryV89».«AffinePublic».«simultaneousVectorPrediction» : _root_.«OrdinaryV89».«AffinePublicSpec».«simultaneousVectorPredictionStatement» :=
  @_root_.«OrdinaryV89».«AffinePublic».«simultaneousVectorPrediction_conditional» (@_root_.«OrdinaryV89».«AffineScalarPrediction».«scalarPrediction»)
