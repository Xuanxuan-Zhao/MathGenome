import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineIndependence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineSplit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TwistLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EntropyFactors
import Mathlib.Order.Filter.ENNReal
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set Topology
open scoped ENNReal Topology BigOperators

namespace ComplexShiftLimits

open AffineIndependenceSpec AffineDataSpec AffineSplitSpec
open ShiftSpec (Positive Path ProcessLaw markedEmpiricalLaw IsMarkedShiftLimitAlong)
open ResidueSpec (ProfiniteInt)
open FourierTestsSpec (UnitDisc)
open ShiftLimits.ProcessSpec (iid shiftedRow firstProcessMarginal secondProcessMarginal)
open BackgroundJoining (expandedLaw expandedEmpiricalLaw expand collect)
open EntropySpec (processEntropy)

noncomputable section

local instance : PolishSpace (UnitDisc : Type) :=
  (Metric.isClosed_closedBall : IsClosed UnitDisc).polishSpace
local instance : CompactSpace (UnitDisc : Type) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
local instance : SFinite ResidueSamplingSpec.positionMeasure := by
  unfold ResidueSamplingSpec.positionMeasure
  infer_instance
local instance : PolishSpace Circle :=
  (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (TwistAlphabet k) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (ResidualAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (Path (TwistAlphabet k)) := Pi.borelSpace
local instance (k : ℕ) : BorelSpace (ℝ × Path (TwistAlphabet k)) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Background k) := Prod.borelSpace
local instance (k : ℕ) : BorelSpace (Sample k) := Prod.borelSpace
local instance (k : ℕ) : OpensMeasurableSpace (Sample k) := BorelSpace.opensMeasurable
local instance (k : ℕ) : BorelSpace (ResidualAlphabet k × Background k) := Prod.borelSpace

open private map_comp continuous_expand continuous_collect collect_expandedEmpiricalLaw
  stationary_map continuous_pairPaths from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.BackgroundJoining
open private compact_independence Residual Residual.mk from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointRows
open private integral_uniformPrefix from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseAverage

private theorem affineTime_eq {k : ℕ} (L : AffineForms k) (D : Positive)
    (hD : ∀ j, (L.slope j).val ∣ D.val) (j : Fin k) (n : ℕ) :
    ((D.val * n : ℕ) : ℤ) + affineTime L D j =
      ((slopeQuotient L D hD j).val : ℤ) * affineArgument L j n := by
  have hd : ((D.val / (L.slope j).val : ℕ) : ℤ) * ((L.slope j).val : ℤ) =
      (D.val : ℤ) := by exact_mod_cast Nat.div_mul_cancel (hD j)
  change ((D.val * n : ℕ) : ℤ) + _ =
    ((D.val / (L.slope j).val : ℕ) : ℤ) *
      (((L.slope j).val : ℤ) * n + L.intercept j)
  rw [Nat.cast_mul, mul_add, ← mul_assoc, hd]
  rfl

theorem affineReadings : affineReadingsStatement := by
  intro k L D hD
  have hq (j : Fin k) :
      ((slopeQuotient L D hD j).val : ℝ) * ((L.slope j).val : ℝ) = (D.val : ℝ) := by
    change ((D.val / (L.slope j).val : ℕ) : ℝ) * ((L.slope j).val : ℝ) = (D.val : ℝ)
    exact_mod_cast Nat.div_mul_cancel (hD j)
  have ht (j : Fin k) : (affineTime L D j : ℝ) = (D.val : ℝ) * affineRatio L j := by
    have ha : ((L.slope j).val : ℝ) ≠ 0 := by exact_mod_cast (L.slope j).ne_zero
    unfold affineTime
    rw [Int.cast_mul, Int.cast_natCast]
    change ((slopeQuotient L D hD j).val : ℝ) * _ = _ * (_ / _)
    rw [← hq j]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    apply L.distinctRatios
    apply mul_left_cancel₀ (show (D.val : ℝ) ≠ 0 by exact_mod_cast D.ne_zero)
    change (D.val : ℝ) * affineRatio L a = (D.val : ℝ) * affineRatio L b
    rw [← ht, ← ht, hab]
  · intro f hf h₁ n j
    rw [affineTime_eq L D hD]
    have hqpos : (0 : ℤ) < (slopeQuotient L D hD j).val := by exact_mod_cast (slopeQuotient L D hD j).pos
    by_cases hp : 0 < affineArgument L j n
    · rw [ShiftSpec.extend, ShiftSpec.extend, dite_eq_left hp, dite_eq_left (mul_pos hqpos hp)]
      have hm : (⟨(((slopeQuotient L D hD j).val : ℤ) *
          affineArgument L j n).toNat, Int.pos_iff_toNat_pos.mp (mul_pos hqpos hp)⟩ : Positive) =
          @HMul.hMul Positive Positive Positive inferInstance (slopeQuotient L D hD j)
            ⟨(affineArgument L j n).toNat, Int.pos_iff_toNat_pos.mp hp⟩ := by
        apply PNat.eq
        change (((slopeQuotient L D hD j).val : ℤ) * affineArgument L j n).toNat =
          (slopeQuotient L D hD j).val * (affineArgument L j n).toNat
        rw [Int.toNat_mul hqpos.le hp.le, Int.toNat_natCast]
      let a : Positive := ⟨(affineArgument L j n).toNat, Int.pos_iff_toNat_pos.mp hp⟩
      rw [hm]
      change f j a = f j (slopeQuotient L D hD j * a)
      rw [hf j, h₁, one_mul]
    · have hn := mul_nonpos_of_nonneg_of_nonpos hqpos.le (le_of_not_gt hp)
      simp [ShiftSpec.extend, hp, not_lt.mpr hn]
  · intro t n j hp
    rw [affineTime_eq L D hD]
    have hqpos : (0 : ℤ) < (slopeQuotient L D hD j).val := by exact_mod_cast (slopeQuotient L D hD j).pos
    change _ = _ * ShiftSpec.extend (fun m => ShiftSpec.twist (t j) m.val) _
    rw [ShiftSpec.extend, dite_eq_left (mul_pos hqpos hp)]
    change _ = _ * ShiftSpec.twist (t j) (((slopeQuotient L D hD j).val : ℤ) *
      affineArgument L j n).toNat
    rw [Int.toNat_mul hqpos.le hp.le, Int.toNat_natCast,
      ShiftLimits.Phase.map_mul _ (slopeQuotient L D hD j).pos (Int.pos_iff_toNat_pos.mp hp)]
    have hcancel : ShiftSpec.twist (-t j) (slopeQuotient L D hD j).val *
        ShiftSpec.twist (t j) (slopeQuotient L D hD j).val = 1 := by
      change Circle.exp (-t j * _) * Circle.exp (t j * _) = 1
      rw [← Circle.exp_add, neg_mul, neg_add_cancel, Circle.exp_zero]
    rw [← mul_assoc, hcancel, one_mul]

private theorem scaledRestriction_tendsto {A : Type*} [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A]
    [MeasurableSpace A] [BorelSpace A] {P Q : ℕ → ProbabilityMeasure A}
    {p q : ProbabilityMeasure A} (h : Tendsto P atTop (𝓝 p))
    {s : Set A} (_hs : MeasurableSet s) (hnull : (p : Measure A) (s \ interior s) = 0)
    (c : ℝ≥0∞) (hc : c ≠ ∞) (he : ∀ i, (Q i : Measure A) = c • (P i : Measure A).restrict s)
    (hq : (q : Measure A) = c • (p : Measure A).restrict s) :
    Tendsto Q atTop (𝓝 q) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  simp only [hq, he, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hU.measurableSet]
  rw [ENNReal.liminf_const_mul_of_ne_top hc]
  apply mul_le_mul_of_nonneg_left
  rotate_left
  · exact zero_le
  have hzero : (p : Measure A) ((U ∩ s) \ (U ∩ interior s)) = 0 :=
    measure_mono_null (by
      intro x hx
      exact ⟨hx.1.2, fun hi => hx.2 ⟨hx.1.1, hi⟩⟩) hnull
  rw [← measure_inter_add_sdiff (μ := (p : Measure A)) (U ∩ s)
    (hU.inter isOpen_interior).measurableSet, hzero, add_zero,
    inter_eq_right.mpr (inter_subset_inter_right U interior_subset)]
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h (hU.inter isOpen_interior)).trans
    (liminf_le_liminf (Eventually.of_forall fun i => measure_mono
      (inter_subset_inter_right U interior_subset)))

private theorem uniformPrefix_singleton (N : Positive) (n : ℕ) :
    (ShiftSpec.uniformPrefix N : Measure ℕ) {n} =
      if n ∈ Icc 1 N.val then (N.val : ℝ≥0∞)⁻¹ else 0 := by
  classical
  change ProbabilityTheory.uniformOn (Icc 1 N.val) {n} = _
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply (measurableSet_Icc)]
  have hcard : Measure.count (Icc 1 N.val) = (N.val : ℝ≥0∞) := by
    rw [← Finset.coe_Icc, Measure.count_apply_finset, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hcard]
  by_cases hn : n ∈ Icc 1 N.val
  · rw [ite_eq_left hn, inter_comm, singleton_inter_of_mem hn, Measure.count_singleton, mul_one]
  · rw [ite_eq_right hn, inter_comm, singleton_inter_of_notMem hn, measure_empty, mul_zero]

private theorem prefixRestrict_pos (D N : Positive) :
    (D.val : ℝ≥0∞) • (ShiftSpec.uniformPrefix (D * N) : Measure ℕ).restrict
        {m | (m : ℝ) / ((D * N).val : ℝ) ≤ 1 / (D.val : ℝ)} =
      (ShiftSpec.uniformPrefix N : Measure ℕ) := by
  classical
  have hc (m : ℕ) : (m : ℝ) / ((D * N).val : ℝ) ≤ 1 / (D.val : ℝ) ↔ m ≤ N.val := by
    have hD : (0 : ℝ) < D.val := by exact_mod_cast D.pos
    have hN : (0 : ℝ) < N.val := by exact_mod_cast N.pos
    change (m : ℝ) / ((D.val * N.val : ℕ) : ℝ) ≤ 1 / (D.val : ℝ) ↔ _
    rw [Nat.cast_mul, div_mul_eq_div_div_swap, div_le_div_iff_of_pos_right hD, div_le_one hN]
    exact_mod_cast Iff.rfl (a := m ≤ N.val)
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton _)]
  by_cases h : m ≤ N.val
  · have h' : m ∈ {m : ℕ | (m : ℝ) / ((D * N).val : ℝ) ≤ 1 / (D.val : ℝ)} := (hc m).mpr h
    rw [singleton_inter_of_mem h', uniformPrefix_singleton, uniformPrefix_singleton]
    have hw : N.val ≤ (D * N).val := Nat.le_mul_of_pos_left _ D.pos
    have hm : m ≤ (D * N).val := h.trans hw
    by_cases hp : 1 ≤ m
    · rw [ite_eq_left ⟨hp, hm⟩, ite_eq_left ⟨hp, h⟩]
      change (D.val : ℝ≥0∞) * (((D.val * N.val : ℕ) : ℝ≥0∞))⁻¹ = _
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (show (D.val : ℝ≥0∞) ≠ 0 by exact_mod_cast D.ne_zero))
        (Or.inl (ENNReal.natCast_ne_top D.val)), ← mul_assoc,
        ENNReal.mul_inv_cancel (show (D.val : ℝ≥0∞) ≠ 0 by exact_mod_cast D.ne_zero) (ENNReal.natCast_ne_top _), one_mul]
    · rw [ite_eq_right fun hx => hp hx.1, ite_eq_right fun hx => hp hx.1, smul_zero]
  · have h' : m ∉ {m : ℕ | (m : ℝ) / ((D * N).val : ℝ) ≤ 1 / (D.val : ℝ)} :=
      fun hh => h ((hc m).mp hh)
    rw [singleton_inter_of_notMem h', measure_empty, smul_zero, uniformPrefix_singleton,
      ite_eq_right fun hx => h hx.2]

private theorem prefixRestrict_dvd (D N : Positive) :
    (D.val : ℝ≥0∞) • (ShiftSpec.uniformPrefix (D * N) : Measure ℕ).restrict
        {m | D.val ∣ m} =
      (ShiftSpec.uniformPrefix N : Measure ℕ).map (D.val * ·) := by
  classical
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases h : D.val ∣ m
  · obtain ⟨n, rfl⟩ := h
    have hd : D.val * n ∈ {m | D.val ∣ m} := dvd_mul_right _ _
    have he : (fun x : ℕ => D.val * x) ⁻¹' {D.val * n} = {n} := by
      ext x
      simpa only [mem_preimage, mem_singleton_iff] using
        (Nat.mul_left_cancel_iff D.pos : D.val * x = D.val * n ↔ x = n)
    rw [singleton_inter_of_mem hd, he, uniformPrefix_singleton, uniformPrefix_singleton]
    have hi : D.val * n ∈ Icc 1 (D * N).val ↔ n ∈ Icc 1 N.val := by
      change 1 ≤ D.val * n ∧ D.val * n ≤ D.val * N.val ↔ 1 ≤ n ∧ n ≤ N.val
      have hz : D.val ≠ 0 := D.ne_zero
      simp only [Nat.mul_le_mul_left_iff D.pos, Nat.one_le_iff_ne_zero, mul_ne_zero_iff]
      tauto
    simp only [hi]
    split_ifs
    · change (D.val : ℝ≥0∞) * (((D.val * N.val : ℕ) : ℝ≥0∞))⁻¹ = _
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (show (D.val : ℝ≥0∞) ≠ 0 by exact_mod_cast D.ne_zero))
        (Or.inl (ENNReal.natCast_ne_top D.val)), ← mul_assoc,
        ENNReal.mul_inv_cancel (show (D.val : ℝ≥0∞) ≠ 0 by exact_mod_cast D.ne_zero) (ENNReal.natCast_ne_top _), one_mul]
    · exact smul_zero _
  · have he : (fun x : ℕ => D.val * x) ⁻¹' {m} = ∅ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun hh => h ⟨x, hh.symm⟩
    have h' : m ∉ {m : ℕ | D.val ∣ m} := h
    rw [singleton_inter_of_notMem h', he, measure_empty, smul_zero, measure_empty]

private theorem distance_eq_residualPrimeDistance (M : ℕ) (r : Positive → ℂ) :
    ResidualRoundingSpec.distanceToOne M r = residualPrimeDistance M r := by
  classical
  unfold ResidualRoundingSpec.distanceToOne residualPrimeDistance ResidueSpec.primesThrough
  let g (p : ℕ) := (1 - (r ⟨max p 1, by omega⟩).re) / (p : ℝ)
  change (∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, g p) = _
  calc
    _ = ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, g p := by
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      exact ⟨fun ⟨hp, h⟩ => ⟨by omega, h⟩, fun ⟨hp, h⟩ =>
        ⟨⟨h.one_lt.le, by omega⟩, h⟩⟩
    _ = ∑ p ∈ (Finset.range (M + 1)).subtype Nat.Prime, g p.val := by
      rw [Finset.sum_subtype_eq_sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [g, AffineFactorsSpec.affinePrimePower, max_eq_left p.property.one_lt.le]

private theorem twist_marginal_entropy (M : ℕ → Positive) (t : ℕ → ℝ) (C : ℝ)
    (hM : TwistLimitsSpec.CutoffsDiverge M) (ht : TwistLimitsSpec.HasPolynomialHeight M t C)
    (τ : ProcessLaw Circle)
    (h : Tendsto (fun i => (TwistLimitsSpec.sampleLaw (M i) (t i)).map
      (fun x => x.1.2)) atTop (𝓝 τ)) : processEntropy τ = 0 := by
  obtain ⟨σ, hσ, hs | hp⟩ := extractTwistScale M t C hM ht
  · obtain ⟨s, η, hs⟩ := hs
    have hl := fixedTwistLimit (M ∘ σ) (t ∘ σ) C s η (hM.comp hσ.tendsto_atTop)
      (fun i => ht (σ i)) hs
    have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl continuous_fst.snd
    rw [tendsto_nhds_unique (h.comp hσ.tendsto_atTop) hw]
    have he : (TwistLimitsSpec.withResidues (PolynomialSpec.fixedPhasePositionLaw s η)).map
        (fun x => x.1.2) = PolynomialSpec.fixedPhaseLaw s η := by
      change ProbabilityMeasure.map _ (Prod.snd ∘ Prod.fst) = _
      rw [← map_comp _ measurable_fst measurable_snd]
      have hf : (TwistLimitsSpec.withResidues (PolynomialSpec.fixedPhasePositionLaw s η)).map
          Prod.fst = PolynomialSpec.fixedPhasePositionLaw s η := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        exact measurePreserving_fst.map_eq
      rw [hf]
      exact fixedPhasePositionLaw_snd s η
    rw [he]
    exact fixedPhaseEntropyZero s η
  · obtain ⟨d, β, hp⟩ := hp
    have hl := polynomialTwistLimit (M ∘ σ) (t ∘ σ) C d β (hM.comp hσ.tendsto_atTop)
      (fun i => ht (σ i)) hp
    have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl continuous_fst.snd
    rw [tendsto_nhds_unique (h.comp hσ.tendsto_atTop) hw]
    have he : (TwistLimitsSpec.withResidues (PolynomialSpec.polynomialPhasePositionLaw d β)).map
        (fun x => x.1.2) = PolynomialSpec.polynomialPhaseLaw d β := by
      change ProbabilityMeasure.map _ (Prod.snd ∘ Prod.fst) = _
      rw [← map_comp _ measurable_fst measurable_snd]
      have hf : (TwistLimitsSpec.withResidues (PolynomialSpec.polynomialPhasePositionLaw d β)).map
          Prod.fst = PolynomialSpec.polynomialPhasePositionLaw d β := by
        apply ProbabilityMeasure.toMeasure_injective
        rw [ProbabilityMeasure.toMeasure_map]
        exact measurePreserving_fst.map_eq
      rw [hf]
      exact polynomialPhasePositionLaw_snd d β
    rw [he]
    exact polynomialPhaseEntropyZero d β

private def reorderMarked {k : ℕ} (x : ProfiniteInt × ℝ ×
    Path (ResidualAlphabet k × TwistAlphabet k)) : Sample k :=
  (fun h => (x.2.2 h).1, x.1, x.2.1, fun h => (x.2.2 h).2)

private theorem continuous_reorderMarked (k : ℕ) : Continuous (reorderMarked (k := k)) :=
  (continuous_pi fun h => ((continuous_apply h).comp continuous_snd.snd).fst).prodMk
    (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_pi fun h => ((continuous_apply h).comp continuous_snd.snd).snd)))

private theorem probability_fst_product {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    (productLaw μ ν).map Prod.fst = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.fst ((μ : Measure A).prod (ν : Measure B)) = _
  simp

private theorem probability_snd_product {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    (productLaw μ ν).map Prod.snd = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.snd ((μ : Measure A).prod (ν : Measure B)) = _
  simp

theorem affineFullLimit : fullLimitStatement := by
  classical
  intro k L D hD N r t hr hN hmul hone hdist hpoly
  obtain ⟨B, hB⟩ := hdist
  obtain ⟨C, K, hC⟩ := hpoly
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨offset, hoffset⟩ := eventually_atTop.mp ((tendsto_atTop.mp hN) A)
  let M i := D * N i
  have hM : Tendsto (fun i => (M i).val) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ D.pos) hN
  have hheight (i : ℕ) (hi : offset ≤ i) (j : Fin k) :
      |t i j| ≤ ((M i).val : ℝ) ^ ((K + 1 : ℕ) : ℝ) := by
    have hNM : (N i).val ≤ (M i).val := Nat.le_mul_of_pos_left _ D.pos
    have hNM' : ((N i).val : ℝ) ≤ (M i).val := by exact_mod_cast hNM
    have hCM : C ≤ (M i).val := hA.trans (by exact_mod_cast (hoffset i hi).trans hNM)
    rw [Real.rpow_natCast, pow_succ, mul_comm]
    exact (hC i j).trans ((mul_le_mul_of_nonneg_right hCM (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNM' _) (by positivity)))
  let rows (i : ℕ) (h : ℤ) := (residualRow (r i) (hr i) h, twistRow (t i) h)
  let joint i := expandedEmpiricalLaw (rows i) (M i)
  let E := ResidualAlphabet k
  let F := TwistAlphabet k
  let : BorelSpace (F × BackgroundJoiningSpec.Marks) := Prod.borelSpace
  let : BorelSpace (E × (F × BackgroundJoiningSpec.Marks)) := Prod.borelSpace
  let : BorelSpace (Path (E × (F × BackgroundJoiningSpec.Marks))) := Pi.borelSpace
  let : BorelSpace (Path (F × BackgroundJoiningSpec.Marks)) := Pi.borelSpace
  obtain ⟨jointLimit, σ₀, hσ₀, hjointLimit⟩ := probabilityMeasureSubsequence (fun i => joint (i + offset))
  let u i := σ₀ i + offset
  have hu : StrictMono u := fun i j hij => Nat.add_lt_add_right (hσ₀ hij) _
  have hjoint : Tendsto (fun i => joint (u i)) atTop (𝓝 jointLimit) := hjointLimit
  let μ := jointLimit.map collect
  have hm : IsMarkedShiftLimitAlong (fun i => rows (u i)) (fun i => M (u i)) μ := by
    refine ⟨hM.comp hu.tendsto_atTop, ?_⟩
    have hx := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint continuous_collect
    simpa only [joint, collect_expandedEmpiricalLaw] using hx
  have hex : Tendsto (fun i => joint (u i)) atTop (𝓝 (expandedLaw μ)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm.2 continuous_expand
  let μR := firstProcessMarginal (expandedLaw μ)
  let v (j : Fin k) : C(ResidualAlphabet k, ℂ) :=
    ⟨fun x => (x j : ℂ), continuous_subtype_val.comp (continuous_apply j)⟩
  have hv : Function.Injective (fun x j => v j x) :=
    fun x y h => funext fun j => Subtype.ext (congrFun h j)
  have hR : Tendsto (fun i => ShiftSpec.empiricalLaw (residualRow (r (u i)) (hr (u i))) (M (u i)))
      atTop (𝓝 μR) := by
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hex
      (continuous_pi fun h : ℤ => (continuous_apply h).fst)
    change Tendsto (fun i => firstProcessMarginal (joint (u i))) atTop (𝓝 μR) at hh
    simpa only [joint, BackgroundJoining.firstExpandedEmpiricalLaw] using hh
  have hiid := compact_independence v hv (fun i => M (u i))
    (fun i => residualRow (r (u i)) (hr (u i))) μR (fun i => r (u i))
    (fun j => Residual.mk (fun i => hmul (u i) j) (fun i => hr (u i) j)
      (fun p _ => tendsto_const_nhds.congr' ((hu.tendsto_atTop.eventually (hone j p)).mono
        (fun _ he => he.symm))) ⟨B, fun i => by
          rw [distance_eq_residualPrimeDistance]
          exact hB (u i) j⟩) (fun _ _ _ => rfl) hm.1 hR
  let ν := μR.map (fun x => x (0 : ℤ))
  let η := secondProcessMarginal (expandedLaw μ)
  let τ := firstProcessMarginal η
  have hstat := (BackgroundJoining.expandedStationary _ _ _ hm).1
  have hsη : ShiftLimits.ProcessSpec.Stationary η :=
    stationary_map _ hstat _ (measurable_pi_iff.mpr fun h => measurable_snd.comp (measurable_pi_apply h))
      (fun _ => rfl)
  have hsτ : ShiftLimits.ProcessSpec.Stationary τ :=
    stationary_map _ hsη _ (measurable_pi_iff.mpr fun h => measurable_fst.comp (measurable_pi_apply h))
      (fun _ => rfl)
  have hτ : processEntropy τ = 0 := by
    apply processEntropyJoiningZero τ hsτ
    intro j
    apply twist_marginal_entropy (fun i => M (u i)) (fun i => t (u i) j)
      ((K + 1 : ℕ) : ℝ) hm.1 (fun i => hheight _ (Nat.le_add_left _ _) j)
    have hproj : Continuous (fun x : Path (E × (F × BackgroundJoiningSpec.Marks)) =>
        fun h : ℤ => (x h).2.1 j) :=
      continuous_pi fun h => (continuous_apply j).comp (continuous_apply h).snd.fst
    have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hex hproj
    convert hh using 1
    · funext i
      unfold joint expandedEmpiricalLaw BackgroundJoiningSpec.expandedEmpiricalLaw
      simp only [BackgroundJoiningSpec.expandedLaw, ShiftSpec.markedEmpiricalLaw,
        TwistLimitsSpec.sampleLaw]
      rw [map_comp _ (measurable_of_countable _) measurable_fst.snd,
        map_comp _ (measurable_of_countable _) continuous_expand.measurable,
        map_comp _ (measurable_of_countable _) hproj.measurable]
      rfl
    · congr 1
      apply ProbabilityMeasure.toMeasure_injective
      simp only [τ, η, ShiftLimits.ProcessSpec.processMarginal, firstProcessMarginal,
        secondProcessMarginal, ProbabilityMeasure.toMeasure_map]
      have ha : Measurable (fun (x : Path (E × (F × BackgroundJoiningSpec.Marks))) (i : ℤ) => (x i).2) :=
        measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i)
      have hb : Measurable (fun (x : Path (F × BackgroundJoiningSpec.Marks)) (i : ℤ) => (x i).1) :=
        measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)
      have hc : Measurable (ShiftLimits.ProcessSpec.componentPath (E := fun _ : Fin k => Circle) j) :=
        measurable_pi_iff.mpr fun h => (measurable_pi_apply j).comp (measurable_pi_apply h)
      exact (Measure.map_map hb ha ▸ Measure.map_map hc (hb.comp ha))
  have hη := BackgroundJoining.backgroundEntropyZero _ _ _ hm hτ
  have hprod := BackgroundJoining.iidLimit _ _ _ ν η hm hiid rfl hη
  let readBackground (x : Path (F × BackgroundJoiningSpec.Marks)) : Background k :=
    ((x 0).2.1, ((x 0).2.2 : ℝ), fun h => (x h).1)
  have hread : Continuous readBackground := (continuous_apply 0).snd.fst.prodMk
    ((continuous_subtype_val.comp (continuous_apply 0).snd.snd).prodMk
      (continuous_pi fun h => (continuous_apply h).fst))
  let ρ := η.map readBackground
  have hsplit : μ.map reorderMarked = productLaw (iid ν) ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hprod]
    have hp : Measurable (fun p : Path E × Path (F × BackgroundJoiningSpec.Marks) =>
        BackgroundJoiningSpec.collect (ShiftLimits.ProcessSpec.pairPaths p.1 p.2)) :=
      (continuous_collect.comp continuous_pairPaths).measurable
    rw [Measure.map_map (continuous_reorderMarked k).measurable hp]
    change Measure.map (Prod.map id readBackground)
      ((iid ν : Measure (Path E)).prod (η : Measure (Path (F × BackgroundJoiningSpec.Marks)))) =
      (iid ν : Measure (Path E)).prod (ρ : Measure (Background k))
    rw [← Measure.map_prod_map _ _ measurable_id hread.measurable, Measure.map_id,
      ProbabilityMeasure.toMeasure_map]

  have hlim : Tendsto (fun i => (ShiftSpec.uniformPrefix (M (u i))).map
      (fullSample (M (u i)) (r (u i)) (hr (u i)) (t (u i)))) atTop (𝓝 (productLaw (iid ν) ρ)) := by
    have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm.2 (continuous_reorderMarked k)
    rw [hsplit] at hl
    convert hl using 1
    funext i
    unfold ShiftSpec.markedEmpiricalLaw
    rw [map_comp _ (measurable_of_countable _) (continuous_reorderMarked k).measurable]
    rfl
  have hρ : ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw := by
    let f (x : Sample k) := (x.2.1, x.2.2.1)
    have hf : Continuous f := continuous_snd.fst.prodMk continuous_snd.snd.fst
    have hp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hf
    rw [show f = (fun b : Background k => (b.1, b.2.1)) ∘ Prod.snd from rfl,
      ← map_comp _ measurable_snd (continuous_fst.prodMk continuous_snd.fst).measurable,
      probability_snd_product] at hp
    refine tendsto_nhds_unique ?_ (ResidueSampling.residuePosition (fun i => M (u i)) hm.1)
    convert hp using 1
    funext i
    change _ = (_ : ProbabilityMeasure (Sample k)).map f
    rw [map_comp _ (measurable_of_countable _) hf.measurable]
    rfl
  obtain ⟨c, v', hv', hc⟩ := CompactSpace.tendsto_subseq
    (fun i j => ShiftSpec.twist (-t (u i) j) (slopeQuotient L D hD j).val)
  exact ⟨u ∘ v', ν, ρ, c, hu.comp hv', hlim.comp hv'.tendsto_atTop, hρ, hc⟩

private theorem scaled_map_restrict {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} (hf : Measurable f) (μ : Measure A) {s : Set B} (hs : MeasurableSet s)
    (c : ℝ≥0∞) :
    c • (μ.map f).restrict s = (c • μ.restrict (f ⁻¹' s)).map f := by
  rw [Measure.restrict_map hf hs, Measure.map_smul _ hf.aemeasurable]

private theorem scaled_restrict_product {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ProbabilityMeasure A) (ρ : ProbabilityMeasure B) (s : Set B) (c : ℝ≥0∞) :
    c • ((productLaw μ ρ : ProbabilityMeasure (A × B)) : Measure (A × B)).restrict
        (Prod.snd ⁻¹' s) = (μ : Measure A).prod (c • (ρ : Measure B).restrict s) := by
  rw [show Prod.snd ⁻¹' s = (univ : Set A) ×ˢ s by ext x; simp]
  change c • ((μ : Measure A).prod (ρ : Measure B)).restrict (univ ×ˢ s) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_smul_right]

private def marksOf {k : ℕ} (b : Background k) : ProfiniteInt × ℝ :=
  (b.1, b.2.1)

private theorem continuous_marksOf (k : ℕ) : Continuous (marksOf (k := k)) :=
  continuous_fst.prodMk continuous_snd.fst

private theorem continuous_quotient (D : Positive) : Continuous (quotient D) := by
  classical
  let : NeZero D.val := ⟨D.ne_zero⟩
  let s := OrdinaryV89.ApDivisionSpec.zeroClass D.val
  have hs : IsClopen s := (OrdinaryV89.ApDivision.image D.val).2.2.2
  have he : s.piecewise (quotient D) (fun _ => 0) = quotient D := by
    funext x
    by_cases hx : x ∈ s
    · simp [Set.piecewise, hx]
    · have hq : quotient D x = 0 := by
        unfold quotient
        exact dite_eq_right hx
      simp [Set.piecewise, hx, hq]
  rw [← he]
  apply continuous_piecewise
  · rw [hs.frontier_eq]
    simp
  · rw [hs.1.closure_eq, continuousOn_iff_continuous_domRestrict]
    let e := OrdinaryV89.ApDivision.divisionHomeomorph D.val
    have he' : (fun x : s => quotient D x.val) = e.symm :=
      funext fun x => by
        unfold quotient
        exact dite_eq_left x.property
    change Continuous (fun x : s => quotient D x.val)
    rw [he']
    exact e.symm.continuous
  · exact continuousOn_const

private theorem quotient_multiply (D : Positive) (z : ProfiniteInt) :
    quotient D (OrdinaryV89.ApDivisionSpec.multiply D.val z) = z := by
  classical
  let : NeZero D.val := ⟨D.ne_zero⟩
  let e := OrdinaryV89.ApDivision.divisionHomeomorph D.val
  have hz : OrdinaryV89.ApDivisionSpec.multiply D.val z ∈ OrdinaryV89.ApDivisionSpec.zeroClass D.val :=
    (e z).property
  unfold quotient
  rw [dite_eq_left hz]
  exact e.symm_apply_apply z

private theorem isClopen_divisible {k : ℕ} (D : Positive) :
    IsClopen (divisible (k := k) D) := by
  let : NeZero D.val := ⟨D.ne_zero⟩
  exact (OrdinaryV89.ApDivision.image D.val).2.2.2.preimage continuous_fst

private theorem conditioned_marks {k : ℕ} (D : Positive) (ρ : ProbabilityMeasure (Background k))
    (hρ : ρ.map marksOf = ResidueSamplingSpec.residuePositionLaw) :
    Measure.map marksOf (Measure.map (dividedBackground D)
      ((D.val : ℝ≥0∞) • (ρ : Measure (Background k)).restrict (divisible D))) =
      (ResidueSamplingSpec.residuePositionLaw : Measure (ProfiniteInt × ℝ)) := by
  let : NeZero D.val := ⟨D.ne_zero⟩
  have hdiv : Continuous (dividedBackground (k := k) D) :=
    ((continuous_quotient D).comp continuous_fst).prodMk continuous_snd
  have hq := (continuous_quotient D).measurable
  let S := OrdinaryV89.ApDivisionSpec.zeroClass D.val
  have hS := (OrdinaryV89.ApDivision.image D.val).2.2.2.1.measurableSet
  have he : Measure.map marksOf (ρ : Measure (Background k)) =
      ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure := congrArg
        ProbabilityMeasure.toMeasure hρ
  have hm := (OrdinaryV89.ApDivision.image D.val).1.measurable
  rw [Measure.map_map (continuous_marksOf k).measurable hdiv.measurable]
  change Measure.map (Prod.map (quotient D) id ∘ marksOf) _ = _
  rw [← Measure.map_map (hq.prodMap measurable_id) (continuous_marksOf k).measurable]
  have hpre : marksOf (k := k) ⁻¹' (S ×ˢ (univ : Set ℝ)) = divisible D := by
    ext b
    simp [marksOf, divisible, S]
  rw [← hpre, ← scaled_map_restrict (continuous_marksOf k).measurable ρ
    (hS.prod MeasurableSet.univ), he]
  change Measure.map (Prod.map (quotient D) id)
    ((D.val : ℝ≥0∞) • (ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure).restrict
      (S ×ˢ univ)) = _
  rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.prod_smul_left,
    ← OrdinaryV89.ApDivision.pushforward D.val, ← Measure.map_prod_map _ _ hq measurable_id,
    Measure.map_map hq hm]
  simp [Function.comp_def, quotient_multiply]
  rfl

private theorem iid_select {k : ℕ} (ν : ProbabilityMeasure (ResidualAlphabet k))
    (a : Fin k → ℤ) (ha : Function.Injective a) :
    Measure.map (fun (x : Path (ResidualAlphabet k)) j => x (a j) j)
      (iid ν : Measure (Path (ResidualAlphabet k))) =
      Measure.pi (fun j : Fin k => (ν.map (fun v => v j) : Measure UnitDisc)) := by
  classical
  let H := Finset.univ.image a
  let e : Fin k ≃ H := Equiv.ofBijective
    (fun j => ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
    ⟨fun _ _ h => ha (congrArg Subtype.val h), by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h.property
      exact ⟨j, Subtype.ext hj⟩⟩
  let p (x : H → ResidualAlphabet k) : Fin k → ResidualAlphabet k := fun j => x (e j)
  let v (x : Fin k → ResidualAlphabet k) : ResidualAlphabet k := fun j => x j j
  have hp : Measurable p := measurable_pi_iff.mpr fun j => measurable_pi_apply (e j)
  have hv : Measurable v := measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply j).comp (measurable_pi_apply j)
  change Measure.map ((v ∘ p) ∘ H.restrict) (Measure.infinitePi (fun _ : ℤ => (ν : Measure (ResidualAlphabet k)))) = _
  rw [← Measure.map_map (hv.comp hp) (measurable_pi_iff.mpr fun j => measurable_pi_apply (j : ℤ)),
    Measure.infinitePi_map_restrict, ← Measure.map_map hv hp]
  have hep : Measure.map p (Measure.pi (fun _ : H => (ν : Measure (ResidualAlphabet k)))) =
      Measure.pi (fun _ : Fin k => (ν : Measure (ResidualAlphabet k))) := by
    have h := (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin k =>
      (ν : Measure (ResidualAlphabet k))) e.symm).map_eq
    convert h using 2
    funext x j
    simpa only [p, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ResidualAlphabet k) e.symm x (e j)).symm
  rw [hep]
  exact Measure.pi_map_pi (fun j => (measurable_pi_apply j).aemeasurable)

theorem affineResidualLimit : affineLimitStatement := by
  classical
  intro k L D hD N r t hr ν ρ hmul hone hweak hρ
  let M i := D * N i
  let f i := fullSample (M i) (r i) (hr i) (t i)
  let P i := (ShiftSpec.uniformPrefix (M i)).map (f i)
  let s : Set (Sample k) := Prod.snd ⁻¹' divisible D
  have hs : IsClopen s := (isClopen_divisible D).preimage continuous_snd
  let ρ' : Measure (Background k) := (D.val : ℝ≥0∞) • (ρ : Measure _).restrict (divisible D)
  have hdiv : Continuous (dividedBackground (k := k) D) :=
    ((continuous_quotient D).comp continuous_fst).prodMk continuous_snd
  have hm := conditioned_marks D ρ hρ
  have hρ' : IsProbabilityMeasure ρ' := by
    let : IsProbabilityMeasure (ρ'.map (dividedBackground D)) := by
      have h : IsProbabilityMeasure (Measure.map marksOf (ρ'.map (dividedBackground D))) := by
        change IsProbabilityMeasure (Measure.map marksOf (Measure.map (dividedBackground D)
          ((D.val : ℝ≥0∞) • (ρ : Measure (Background k)).restrict (divisible D))))
        rw [hm]
        infer_instance
      exact Measure.isProbabilityMeasure_of_map (continuous_marksOf k).measurable.aemeasurable
    exact Measure.isProbabilityMeasure_of_map hdiv.measurable.aemeasurable
  let ρ₀ : ProbabilityMeasure (Background k) := ⟨ρ', hρ'⟩
  let ρD := ρ₀.map (dividedBackground D)
  refine ⟨ρD, ProbabilityMeasure.toMeasure_map _, ProbabilityMeasure.toMeasure_injective hm, ?_⟩
  let Q i := (ShiftSpec.uniformPrefix (N i)).map (fun n => f i (D.val * n))
  have hQ i : (Q i : Measure (Sample k)) = (D.val : ℝ≥0∞) • (P i : Measure (Sample k)).restrict s := by
    let : NeZero D.val := ⟨D.ne_zero⟩
    have hp : f i ⁻¹' s = {m | D.val ∣ m} := by
      ext m
      change ResidueSpec.residue D.val (m : ProfiniteInt) = 0 ↔ D.val ∣ m
      rw [map_natCast]
      exact ZMod.natCast_eq_zero_iff _ _
    change ((ShiftSpec.uniformPrefix (N i)).map (fun n => f i (D.val * n)) : Measure (Sample k)) =
      (D.val : ℝ≥0∞) • (((ShiftSpec.uniformPrefix (M i)).map (f i)) : Measure (Sample k)).restrict s
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      scaled_map_restrict (measurable_of_countable _) _ hs.1.measurableSet, hp,
      prefixRestrict_dvd, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  have hlim : Tendsto Q atTop (𝓝 (productLaw (iid ν) ρ₀)) :=
    scaledRestriction_tendsto hweak hs.1.measurableSet (by simp [hs.2.interior_eq])
      _ (ENNReal.natCast_ne_top _) hQ (scaled_restrict_product _ _ _ _).symm
  let g (x : Sample k) : ResidualAlphabet k × Background k :=
    ((fun j => x.1 (affineTime L D j) j), dividedBackground D x.2)
  have hg : Continuous g :=
    (continuous_pi fun j => (continuous_apply j).comp ((continuous_apply (affineTime L D j)).comp
      continuous_fst)).prodMk (hdiv.comp continuous_snd)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hg
  have he : (productLaw (iid ν) ρ₀).map g = productLaw
      (⟨Measure.pi (fun j : Fin k => (ν.map (fun v => v j) : Measure UnitDisc)), inferInstance⟩ :
        ProbabilityMeasure (ResidualAlphabet k)) ρD := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map (Prod.map (fun (x : Path (ResidualAlphabet k)) j => x (affineTime L D j) j)
      (dividedBackground D)) ((iid ν : Measure (Path (ResidualAlphabet k))).prod ρ') = _
    let select (x : Path (ResidualAlphabet k)) : ResidualAlphabet k :=
      fun j => x (affineTime L D j) j
    have hselect : Measurable select := measurable_pi_iff.mpr fun j =>
      (measurable_pi_apply j).comp (measurable_pi_apply (affineTime L D j))
    change Measure.map (Prod.map select (dividedBackground D)) _ = _
    rw [← Measure.map_prod_map _ _ hselect hdiv.measurable]
    have hsel := iid_select ν _ (affineReadings L D hD).1
    change Measure.map select _ = _ at hsel
    rw [hsel]
    rfl
  rw [he] at hmap
  apply hmap.congr'
  filter_upwards [Filter.eventually_all.mpr hone] with i hi
  rw [map_comp _ (measurable_of_countable _) hg.measurable]
  congr 1
  funext n
  refine Prod.ext (funext fun j => Subtype.ext ?_) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact ((affineReadings L D hD).2.1 (r i) (hmul i) hi n j).symm
  · change quotient D ((D.val * n : ℕ) : ProfiniteInt) = _
    rw [Nat.cast_mul]
    exact quotient_multiply D (n : ProfiniteInt)
  · change ((D.val * n : ℕ) : ℝ) / ((D.val * (N i).val : ℕ) : ℝ) = _
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by exact_mod_cast D.ne_zero)]

private theorem marks_position {k : ℕ} (ρ : ProbabilityMeasure (Background k))
    (hρ : ρ.map marksOf = ResidueSamplingSpec.residuePositionLaw) :
    Measure.map (fun b : Background k => b.2.1) (ρ : Measure _) =
      ResidueSamplingSpec.positionMeasure := by
  have h := congrArg (fun μ : ProbabilityMeasure (ProfiniteInt × ℝ) =>
    (μ : Measure (ProfiniteInt × ℝ)).map Prod.snd) hρ
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd
    (continuous_marksOf k).measurable] at h
  change _ = Measure.map Prod.snd
    (ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure) at h
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h

/-- Conditioning by position recovers the undilated prefix with the
same iid word law and the correspondingly restricted background. -/
theorem affineResidualPrefixLimit {k : ℕ} (D : Positive) (N : ℕ → Positive)
    (r : ℕ → Fin k → Positive → ℂ) (t : ℕ → Fin k → ℝ)
    (hr : ∀ i j n, ‖r i j n‖ ≤ 1) (ν : ProbabilityMeasure (ResidualAlphabet k))
    (ρ : ProbabilityMeasure (Background k))
    (hweak : Tendsto (fun i => (ShiftSpec.uniformPrefix (D * N i)).map
      (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ)))
    (hρ : ρ.map (fun b => (b.1, b.2.1)) = ResidueSamplingSpec.residuePositionLaw) :
    ∃ ρ₀ : ProbabilityMeasure (Background k),
      (ρ₀ : Measure (Background k)) = (D.val : ℝ≥0∞) • (ρ : Measure (Background k)).restrict
        {b | b.2.1 ≤ 1 / (D.val : ℝ)} ∧
      Tendsto (fun i => (ShiftSpec.uniformPrefix (N i)).map
        (fullSample (D * N i) (r i) (hr i) (t i))) atTop (𝓝 (productLaw (iid ν) ρ₀)) := by
  classical
  let M i := D * N i
  let f i := fullSample (M i) (r i) (hr i) (t i)
  let P i := (ShiftSpec.uniformPrefix (M i)).map (f i)
  let a : ℝ := 1 / (D.val : ℝ)
  let p (b : Background k) := b.2.1
  have hp : Continuous p := continuous_snd.fst
  let s₀ := p ⁻¹' Iic a
  let s : Set (Sample k) := Prod.snd ⁻¹' s₀
  have hs : IsClosed s := isClosed_Iic.preimage (hp.comp continuous_snd)
  have hpos := marks_position ρ hρ
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    apply div_le_one_of_le₀
    · exact_mod_cast D.pos
    · positivity
  have hmass : (ρ : Measure (Background k)) s₀ = (D.val : ℝ≥0∞)⁻¹ := by
    rw [← Measure.map_apply hp.measurable measurableSet_Iic, hpos,
      ResidueSamplingSpec.positionMeasure, Measure.restrict_apply measurableSet_Iic]
    rw [show Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h, h₀, _⟩; exact ⟨h₀, h⟩
      · rintro ⟨h₀, h⟩; exact ⟨h, h₀, h.trans ha.2⟩]
    rw [Real.volume_Icc, sub_zero]
    simp [a, one_div, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < D.val by exact_mod_cast D.pos)]
  let ρ₀ : ProbabilityMeasure (Background k) :=
    ⟨(D.val : ℝ≥0∞) • (ρ : Measure _).restrict s₀, ⟨by
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hmass]
      exact ENNReal.mul_inv_cancel (by exact_mod_cast D.ne_zero) (ENNReal.natCast_ne_top _)⟩⟩
  have hnull : (productLaw (iid ν) ρ : Measure (Sample k)) (s \ interior s) = 0 := by
    have hsub : s \ interior s ⊆ (p ∘ Prod.snd) ⁻¹' {a} := by
      intro x hx
      apply le_antisymm hx.1
      by_contra! hl
      have hsub' : (p ∘ Prod.snd) ⁻¹' Iio a ⊆ s :=
        fun b hb => show p b.2 ≤ a from (show p b.2 < a from hb).le
      exact hx.2 (interior_maximal hsub' (isOpen_Iio.preimage (hp.comp continuous_snd)) hl)
    apply measure_mono_null hsub
    rw [← Measure.map_apply (hp.comp continuous_snd).measurable (measurableSet_singleton a),
      ← Measure.map_map hp.measurable measurable_snd]
    change Measure.map p (Measure.map Prod.snd ((iid ν : Measure (Path (ResidualAlphabet k))).prod
      (ρ : Measure (Background k)))) {a} = 0
    rw [Measure.map_snd_prod, measure_univ, one_smul, hpos]
    rw [ResidueSamplingSpec.positionMeasure, Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null inter_subset_left (by simp)
  let Q i := (ShiftSpec.uniformPrefix (N i)).map (f i)
  have hQ i : (Q i : Measure (Sample k)) = (D.val : ℝ≥0∞) • (P i : Measure (Sample k)).restrict s := by
    dsimp only [P, Q]
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      scaled_map_restrict (measurable_of_countable _) _ hs.measurableSet]
    exact congrArg (Measure.map (f i)) (prefixRestrict_pos D (N i)).symm
  exact ⟨ρ₀, rfl, scaledRestriction_tendsto hweak hs.measurableSet hnull _
    (ENNReal.natCast_ne_top _) hQ (scaled_restrict_product _ _ _ _).symm⟩

theorem affineResidualPrefixMeans : prefixMeansStatement := by
  intro k D N r t hr ν ρ hweak hρ j
  obtain ⟨ρ₀, _, hlim⟩ := affineResidualPrefixLimit D N r t hr ν ρ hweak hρ
  let g : C(ResidualAlphabet k, ℂ) :=
    ⟨fun v => (v j : ℂ), continuous_subtype_val.comp (continuous_apply j)⟩
  let read (x : Sample k) := x.1 (0 : ℤ)
  have hread : Continuous read := (continuous_apply 0).comp continuous_fst
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hread
  have he : (productLaw (iid ν) ρ₀).map read = ν := by
    change ProbabilityMeasure.map _ ((fun x : Path (ResidualAlphabet k) => x (0 : ℤ)) ∘ Prod.fst) = _
    rw [← map_comp _ measurable_fst (measurable_pi_apply 0), probability_fst_product]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.infinitePi_map_eval _ 0
  rw [he] at hh
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hh
    (BoundedContinuousFunction.mkOfCompact g)
  convert hi using 1
  funext i
  rw [map_comp _ (measurable_of_countable _) hread.measurable, ProbabilityMeasure.toMeasure_map]
  change _ = ∫ v, g v ∂Measure.map (read ∘ fullSample (D * N i) (r i) (hr i) (t i))
    (ShiftSpec.uniformPrefix (N i) : Measure ℕ)
  rw [integral_map (measurable_of_countable _).aemeasurable g.continuous.aestronglyMeasurable]
  change _ = ∫ n, ShiftSpec.extend (r i j) (n : ℤ) ∂(ShiftSpec.uniformPrefix (N i) : Measure ℕ)
  rw [integral_uniformPrefix, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_comm]
  rfl

/-- The limiting affine product contributes precisely the product of the site
means when tested against any complex-valued background observable. -/
theorem affineResidualProductMean {k : ℕ}
    (ν : ProbabilityMeasure (ResidualAlphabet k)) (ρ : ProbabilityMeasure (Background k))
    (G : Background k → ℂ) :
    let μ := (⟨Measure.pi (fun j : Fin k => (ν.map (fun v => v j) : Measure UnitDisc)),
      inferInstance⟩ : ProbabilityMeasure (ResidualAlphabet k))
    (∫ x : ResidualAlphabet k × Background k, (∏ j, (x.1 j : ℂ)) * G x.2
      ∂(productLaw μ ρ : Measure (ResidualAlphabet k × Background k))) =
      (∏ j, siteMeans ν j) * ∫ b, G b ∂(ρ : Measure (Background k)) := by
  intro μ
  change (∫ x : ResidualAlphabet k × Background k, (∏ j, (x.1 j : ℂ)) * G x.2
      ∂((μ : Measure (ResidualAlphabet k)).prod (ρ : Measure (Background k)))) = _
  rw [integral_prod_mul (fun x : ResidualAlphabet k => ∏ j, (x j : ℂ)) G]
  congr 1
  change (∫ x : ResidualAlphabet k, ∏ j, (x j : ℂ) ∂Measure.pi
      (fun j : Fin k => (ν.map (fun v => v j) : Measure UnitDisc))) = _
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin k) (z : UnitDisc) => (z : ℂ))]
  apply Finset.prod_congr rfl
  intro j _
  unfold siteMeans
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map (measurable_pi_apply j).aemeasurable
    continuous_subtype_val.aestronglyMeasurable

/-- Deterministic phase corrections converge jointly with the full marked law. -/
theorem affineLimit_withTwistConstants {A : Type*} [MeasurableSpace A] [TopologicalSpace A]
    [SecondCountableTopology A] [TopologicalSpace.PseudoMetrizableSpace A] [BorelSpace A]
    {k : ℕ} (P : ℕ → ProbabilityMeasure A) (p : ProbabilityMeasure A)
    (c : ℕ → TwistAlphabet k) (v : TwistAlphabet k)
    (hP : Tendsto P atTop (𝓝 p)) (hc : Tendsto c atTop (𝓝 v)) :
    Tendsto (fun i => (P i).map (fun x => (x, c i))) atTop
      (𝓝 (p.map (fun x => (x, v)))) := by
  have hw : Tendsto (fun i => diracProba (c i)) atTop (𝓝 (diracProba v)) :=
    continuous_diracProba.continuousAt.tendsto.comp hc
  have h := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hP.prodMk_nhds hw)
  have he (q : ProbabilityMeasure A) (w : TwistAlphabet k) :
      q.prod (diracProba w) = q.map (fun x => (x, w)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map]
    exact Measure.prod_dirac _
  change Tendsto (fun i => (P i).prod (diracProba (c i))) atTop
    (𝓝 (p.prod (diracProba v))) at h
  simpa only [he] using h

end
end ComplexShiftLimits
