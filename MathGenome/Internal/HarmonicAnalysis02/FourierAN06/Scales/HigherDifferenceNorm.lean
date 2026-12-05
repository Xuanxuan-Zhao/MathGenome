import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HigherDifferenceNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Order.SuccPred.IntervalSucc

/-! Translation differences and dyadic discretization of the inhomogeneous difference norm. -/

open MeasureTheory Set Filter
open scoped ENNReal Function

namespace FourierAN06.Scales.HigherDifference

noncomputable section

abbrev Euclidean := Specs.FourierAN06.Scales.HigherDifference.Euclidean
abbrev EuclideanLp := Specs.FourierAN06.Scales.HigherDifference.EuclideanLp
abbrev translate := @Specs.FourierAN06.Scales.HigherDifference.translate
abbrev difference := @Specs.FourierAN06.Scales.HigherDifference.difference
abbrev modulus := @Specs.FourierAN06.Scales.HigherDifference.modulus
abbrev scaleMeasure := Specs.FourierAN06.Scales.HigherDifference.scaleMeasure
abbrev weightedModulus := @Specs.FourierAN06.Scales.HigherDifference.weightedModulus
abbrev continuousNorm := @Specs.FourierAN06.Scales.HigherDifference.continuousNorm
abbrev dyadicRadius := Specs.FourierAN06.Scales.HigherDifference.dyadicRadius
abbrev dyadicSample := @Specs.FourierAN06.Scales.HigherDifference.dyadicSample
abbrev dyadicNorm := @Specs.FourierAN06.Scales.HigherDifference.dyadicNorm

variable {d : ℕ} {p : ℝ≥0∞}

theorem translate_ae (h : Euclidean d) (f : EuclideanLp d p) :
    translate h f =ᵐ[volume] fun x => f (x + h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)

theorem enorm_translate (h : Euclidean d) (f : EuclideanLp d p) :
    ‖translate h f‖ₑ = ‖f‖ₑ := by
  rw [Lp.enorm_def, Lp.enorm_def]
  exact f.1.eLpNorm_compMeasurePreserving (measurePreserving_add_right volume h)

theorem enorm_difference_le [Fact (1 ≤ p)] (m : ℕ) (h : Euclidean d) (f : EuclideanLp d p) :
    ‖difference m h f‖ₑ ≤ 2 ^ m * ‖f‖ₑ := by
  induction m with
  | zero => simp [difference, Specs.FourierAN06.Scales.HigherDifference.difference]
  | succ m ih =>
    have step : difference (m + 1) h f = translate h (difference m h f) - difference m h f := by
      change ((translate h - 1) ^ (m + 1)) f = _
      rw [pow_succ']
      rfl
    calc
      ‖difference (m + 1) h f‖ₑ ≤ 2 * ‖difference m h f‖ₑ := by
        rw [step, two_mul]
        simpa only [enorm_translate] using
          (enorm_sub_le (a := translate h (difference m h f)) (b := difference m h f))
      _ ≤ 2 * (2 ^ m * ‖f‖ₑ) := mul_le_mul_right ih _
      _ = 2 ^ (m + 1) * ‖f‖ₑ := by rw [pow_succ', mul_assoc]

theorem modulus_monotone (m : ℕ) (f : EuclideanLp d p) : Monotone (modulus m f) := by
  intro a b hab
  refine iSup_le fun h => iSup_le fun hh => ?_
  exact le_iSup_of_le h (le_iSup (fun _ : ‖h‖ ≤ b => ‖difference m h f‖ₑ) (hh.trans hab))

theorem modulus_measurable (m : ℕ) (f : EuclideanLp d p) : Measurable (modulus m f) :=
  (modulus_monotone m f).measurable

theorem weightedModulus_measurable (m : ℕ) (s : ℝ) (f : EuclideanLp d p) :
    Measurable (weightedModulus m s f) :=
  ((measurable_id.pow_const _).ennreal_ofReal).mul (modulus_measurable m f)

theorem modulus_le [Fact (1 ≤ p)] (m : ℕ) (f : EuclideanLp d p) (t : ℝ) :
    modulus m f t ≤ 2 ^ m * ‖f‖ₑ :=
  iSup_le fun h => iSup_le fun _ => enorm_difference_le m h f

theorem dyadicSample_zero_le [Fact (1 ≤ p)] (m : ℕ) (s : ℝ) (f : EuclideanLp d p) :
    dyadicSample m s f 0 ≤ 2 ^ m * ‖f‖ₑ := by
  change ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℕ) * s)) * modulus m f (dyadicRadius 0) ≤ _
  simpa using modulus_le m f (dyadicRadius 0)

private theorem dyadicRadius_zero : dyadicRadius 0 = 1 := pow_zero _

private theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k :=
  pow_pos (by norm_num : 0 < (2 : ℝ)⁻¹) k

private theorem dyadicRadius_succ (k : ℕ) : dyadicRadius (k + 1) = dyadicRadius k / 2 :=
  (pow_succ _ _).trans (div_eq_mul_inv _ _).symm

private theorem dyadicRadius_strictAnti : StrictAnti dyadicRadius := by
  intro i j hij
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij

private theorem dyadicRadius_le_one (k : ℕ) : dyadicRadius k ≤ 1 :=
  (dyadicRadius_strictAnti.antitone (Nat.zero_le k)).trans dyadicRadius_zero.le

theorem dyadicSample_eq_weightedModulus (m : ℕ) (s : ℝ) (f : EuclideanLp d p) (k : ℕ) :
    dyadicSample m s f k = weightedModulus m s f (dyadicRadius k) := by
  have h : (dyadicRadius k) ^ (-s) = (2 : ℝ) ^ ((k : ℝ) * s) := by
    change ((2 : ℝ)⁻¹ ^ k) ^ (-s) = _
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹), mul_neg,
      ← Real.rpow_neg_eq_inv_rpow, neg_neg]
  change _ = ENNReal.ofReal ((dyadicRadius k) ^ (-s)) * modulus m f (dyadicRadius k)
  rw [h]
  rfl

private def dyadicInterval (k : ℕ) : Set ℝ :=
  Ioc (dyadicRadius (k + 1)) (dyadicRadius k)

private theorem dyadicInterval_subset (k : ℕ) : dyadicInterval k ⊆ Ioc 0 1 :=
  fun _ ht => ⟨(dyadicRadius_pos (k + 1)).trans ht.1, ht.2.trans (dyadicRadius_le_one k)⟩

private theorem dyadicInterval_pairwiseDisjoint : Pairwise (Disjoint on dyadicInterval) :=
  dyadicRadius_strictAnti.antitone.pairwise_disjoint_on_Ioc_succ

private theorem iUnion_dyadicInterval : ⋃ k, dyadicInterval k = Ioc 0 1 := by
  refine Subset.antisymm (iUnion_subset dyadicInterval_subset) ?_
  intro t ht
  have hex : ∃ n, dyadicRadius n < t :=
    exists_pow_lt_of_lt_one ht.1 (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hlt := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h, dyadicRadius_zero] at hlt
    exact (hlt.not_ge ht.2).elim
  | succ k =>
    rw [h] at hlt
    exact mem_iUnion.mpr ⟨k, hlt, le_of_not_gt (Nat.find_min hex
      (by rw [h]; exact Nat.lt_succ_self k))⟩

private theorem dyadicInterval_mass (k : ℕ) :
    scaleMeasure (dyadicInterval k) = ENNReal.ofReal (Real.log 2) := by
  have ha := dyadicRadius_pos (k + 1)
  have hb := dyadicRadius_pos k
  have hab : dyadicRadius (k + 1) ≤ dyadicRadius k := dyadicRadius_strictAnti.antitone (Nat.le_succ k)
  have hInt : IntervalIntegrable (fun t : ℝ => t⁻¹) volume
      (dyadicRadius (k + 1)) (dyadicRadius k) :=
    (continuousOn_id.inv₀ fun t ht => by
      rw [uIcc_of_le hab] at ht
      exact (ha.trans_le ht.1).ne').intervalIntegrable
  have hInt' : IntegrableOn (fun t : ℝ => t⁻¹) (dyadicInterval k) volume := by
    simpa only [dyadicInterval, uIoc_of_le hab] using hInt.1
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (dyadicInterval k)] fun t => t⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => inv_nonneg.mpr (ha.trans ht.1).le
  change ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity _ (dyadicInterval k) = _
  have hm : MeasurableSet (dyadicInterval k) := measurableSet_Ioc
  rw [restrict_Ioo_eq_restrict_Ioc, withDensity_apply _ hm,
    Measure.restrict_restrict_of_subset (dyadicInterval_subset k),
    ← ofReal_integral_eq_lintegral_ofReal hInt' hNonneg]
  unfold dyadicInterval
  rw [← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb, dyadicRadius_succ]
  congr 2
  field_simp [hb.ne']

private theorem ae_mem_scaleMeasure : ∀ᵐ t ∂scaleMeasure, t ∈ Ioc (0 : ℝ) 1 := by
  have h : scaleMeasure.restrict (Ioc 0 1) = scaleMeasure := by
    change (((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity _).restrict (Ioc 0 1) =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity _
    rw [restrict_withDensity measurableSet_Ioc, restrict_Ioo_eq_restrict_Ioc,
      Measure.restrict_restrict_of_subset Subset.rfl]
  rw [← h]
  exact ae_restrict_mem measurableSet_Ioc

private def dyadicIndex (t : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, t ∈ dyadicInterval k then h.choose else 0

private theorem dyadicIndex_mem {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ∈ dyadicInterval (dyadicIndex t) := by
  classical
  have h : ∃ k, t ∈ dyadicInterval k := mem_iUnion.mp (iUnion_dyadicInterval ▸ ht)
  simpa only [dyadicIndex, dite_eq_left h] using h.choose_spec

private theorem preimage_dyadicIndex_ae (k : ℕ) :
    dyadicIndex ⁻¹' {k} =ᵐ[scaleMeasure] dyadicInterval k := by
  filter_upwards [ae_mem_scaleMeasure] with t ht
  change (dyadicIndex t = k) = (t ∈ dyadicInterval k)
  exact propext ⟨fun h => h ▸ dyadicIndex_mem ht, fun hk => by
    by_contra h
    exact (Set.disjoint_left.mp (dyadicInterval_pairwiseDisjoint h)) (dyadicIndex_mem ht) hk⟩

private theorem dyadicIndex_aemeasurable : AEMeasurable dyadicIndex scaleMeasure :=
  aemeasurable_to_countable' fun k =>
    (show MeasurableSet (dyadicInterval k) from measurableSet_Ioc).nullMeasurableSet.congr
      (preimage_dyadicIndex_ae k).symm

/-- Each dyadic interval has mass \(\log 2\) for \(dt/t\). -/
private theorem dyadicIndex_map :
    Measure.map dyadicIndex scaleMeasure = ENNReal.ofReal (Real.log 2) • Measure.count := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply_of_aemeasurable dyadicIndex_aemeasurable (measurableSet_singleton k),
    measure_congr (preimage_dyadicIndex_ae k), dyadicInterval_mass]
  simp

private theorem eLpNorm_dyadicStep (b : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    eLpNorm (b ∘ dyadicIndex) q scaleMeasure =
      (ENNReal.ofReal (Real.log 2)) ^ (1 / q).toReal * eLpNorm b q Measure.count := by
  have hb : Measurable b := measurable_of_countable b
  have hlog : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  rw [← eLpNorm_map_measure hb.aestronglyMeasurable dyadicIndex_aemeasurable,
    dyadicIndex_map, eLpNorm_smul_measure_of_ne_zero hlog]
  rfl

private theorem weight_succ (s : ℝ) (k : ℕ) :
    dyadicRadius (k + 1) ^ (-s) = (2 : ℝ) ^ s * dyadicRadius k ^ (-s) := by
  rw [dyadicRadius_succ, div_eq_mul_inv,
    Real.mul_rpow (dyadicRadius_pos k).le (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
    ← Real.rpow_neg_eq_inv_rpow, neg_neg, mul_comm]

private theorem dyadicInterval_bounds (m : ℕ) (s : ℝ) (hs : 0 ≤ s) (f : EuclideanLp d p)
    {k : ℕ} {t : ℝ} (ht : t ∈ dyadicInterval k) :
    dyadicSample m s f (k + 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * weightedModulus m s f t ∧
    weightedModulus m s f t ≤ ENNReal.ofReal ((2 : ℝ) ^ s) * dyadicSample m s f k := by
  have htpos : 0 < t := (dyadicRadius_pos (k + 1)).trans ht.1
  have hlo : dyadicRadius k ^ (-s) ≤ t ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos htpos ht.2 (neg_nonpos.mpr hs)
  have hhi : t ^ (-s) ≤ dyadicRadius (k + 1) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (dyadicRadius_pos _) ht.1.le (neg_nonpos.mpr hs)
  have hweight : ENNReal.ofReal (dyadicRadius (k + 1) ^ (-s)) =
      ENNReal.ofReal ((2 : ℝ) ^ s) * ENNReal.ofReal (dyadicRadius k ^ (-s)) := by
    rw [weight_succ, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  rw [dyadicSample_eq_weightedModulus, dyadicSample_eq_weightedModulus]
  change _ * modulus m f (dyadicRadius (k + 1)) ≤
    _ * (ENNReal.ofReal (t ^ (-s)) * modulus m f t) ∧
    ENNReal.ofReal (t ^ (-s)) * modulus m f t ≤ _ *
      (ENNReal.ofReal (dyadicRadius k ^ (-s)) * modulus m f (dyadicRadius k))
  rw [hweight, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hlo) _)
      (modulus_monotone m f ht.1.le),
    mul_le_mul' ((ENNReal.ofReal_le_ofReal hhi).trans_eq hweight) (modulus_monotone m f ht.2)⟩

theorem seminorm_comparison (s : ℝ) (q : ℝ≥0∞) (hs : 0 ≤ s) (_hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ {d : ℕ} {p : ℝ≥0∞} (m : ℕ) (f : EuclideanLp d p),
        eLpNorm (weightedModulus m s f) q scaleMeasure ≤
          C * eLpNorm (dyadicSample m s f) q Measure.count ∧
        eLpNorm (fun k => dyadicSample m s f (k + 1)) q Measure.count ≤
          C * eLpNorm (weightedModulus m s f) q scaleMeasure := by
  let a := ENNReal.ofReal ((2 : ℝ) ^ s)
  let c := (ENNReal.ofReal (Real.log 2)) ^ (1 / q).toReal
  have ha : a < ∞ := ENNReal.ofReal_lt_top
  have hlog := ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  have hc : c ≠ 0 := (ENNReal.rpow_pos hlog ENNReal.ofReal_ne_top).ne'
  have hc' : c ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hlog.ne' ENNReal.ofReal_ne_top
  let C := max 1 (max (a * c) (c⁻¹ * a))
  refine ⟨C, le_max_left _ _, max_lt ENNReal.one_lt_top (max_lt
    (ENNReal.mul_lt_top ha hc'.lt_top)
    (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hc)) ha)), ?_⟩
  intro d p m f
  let W := weightedModulus m s f
  let B := dyadicSample m s f
  let Btail := fun k => B (k + 1)
  have hW : AEStronglyMeasurable W scaleMeasure := (weightedModulus_measurable m s f).aestronglyMeasurable
  have hB : AEStronglyMeasurable (B ∘ dyadicIndex) scaleMeasure :=
    ((measurable_of_countable B).comp_aemeasurable dyadicIndex_aemeasurable).aestronglyMeasurable
  have hBtail : AEStronglyMeasurable (Btail ∘ dyadicIndex) scaleMeasure :=
    ((measurable_of_countable Btail).comp_aemeasurable dyadicIndex_aemeasurable).aestronglyMeasurable
  have hUpper : eLpNorm W q scaleMeasure ≤ a * eLpNorm (B ∘ dyadicIndex) q scaleMeasure :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hW <|
      ae_mem_scaleMeasure.mono fun _ ht => (dyadicInterval_bounds m s hs f (dyadicIndex_mem ht)).2
  have hLower : eLpNorm (Btail ∘ dyadicIndex) q scaleMeasure ≤ a * eLpNorm W q scaleMeasure :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q hBtail <|
      ae_mem_scaleMeasure.mono fun _ ht => (dyadicInterval_bounds m s hs f (dyadicIndex_mem ht)).1
  rw [eLpNorm_dyadicStep] at hUpper hLower
  change eLpNorm W q scaleMeasure ≤ C * eLpNorm B q Measure.count ∧
    eLpNorm Btail q Measure.count ≤ C * eLpNorm W q scaleMeasure
  constructor
  · rw [← mul_assoc] at hUpper
    exact hUpper.trans (mul_le_mul_left ((le_max_left _ _).trans (le_max_right _ _)) _)
  · have hl := mul_le_mul_right hLower c⁻¹
    change c⁻¹ * (c * eLpNorm Btail q Measure.count) ≤ _ at hl
    rw [ENNReal.inv_mul_cancel_left hc hc', ← mul_assoc] at hl
    exact hl.trans (mul_le_mul_left ((le_max_right _ _).trans (le_max_right _ _)) _)

/-- Successor transports counting measure to counting measure on the positive indices. -/
private theorem count_restrict_nonzero :
    Measure.count.restrict ({0}ᶜ : Set ℕ) = Measure.map Nat.succ Measure.count := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.restrict_apply (measurableSet_singleton n),
    Measure.map_apply (measurable_of_countable Nat.succ) (measurableSet_singleton n)]
  cases n with
  | zero =>
    have h : Nat.succ ⁻¹' {0} = ∅ := by ext k; simp
    simp [h]
  | succ k =>
    have h : Nat.succ ⁻¹' {k.succ} = {k} := by ext j; simp
    simp [h]

private theorem eLpNorm_count_le_head_add_tail (b : ℕ → ℝ≥0∞) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm b q Measure.count ≤ b 0 + eLpNorm (fun k => b (k + 1)) q Measure.count := by
  classical
  let S : Set ℕ := {0}
  have hS : MeasurableSet S := measurableSet_singleton _
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  calc
    eLpNorm b q Measure.count =
        eLpNorm (S.indicator b + Sᶜ.indicator b) q Measure.count := by
      rw [indicator_self_add_compl]
    _ ≤ eLpNorm (S.indicator b) q Measure.count + eLpNorm (Sᶜ.indicator b) q Measure.count :=
      eLpNorm_add_le hq
    _ = b 0 + eLpNorm (fun k => b (k + 1)) q Measure.count := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
        eLpNorm_indicator_eq_eLpNorm_restrict hS.compl.nullMeasurableSet]
      have hhead : Measure.count.restrict S = Measure.dirac 0 := by
        change Measure.count.restrict {0} = _
        rw [Measure.restrict_singleton, Measure.count_singleton, one_smul]
      rw [hhead, eLpNorm_dirac b 0 hq0, enorm_eq_self]
      unfold S
      rw [count_restrict_nonzero, eLpNorm_map_measure (measurable_of_countable b).aestronglyMeasurable
        (measurable_of_countable Nat.succ).aemeasurable]
      rfl

theorem norm_comparison (m : ℕ) (s : ℝ) (q : ℝ≥0∞)
    (_hm : 0 < m) (hs : 0 < s) (_hsm : s < m) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : EuclideanLp d p),
        continuousNorm m s q f ≤ C * dyadicNorm m s q f ∧
        dyadicNorm m s q f ≤ C * continuousNorm m s q f := by
  obtain ⟨C, hC, hCtop, hcomparison⟩ := seminorm_comparison s q hs.le hq
  let D : ℝ≥0∞ := 1 + 2 ^ m + C
  have hD : 1 ≤ D := (le_self_add (b := (2 : ℝ≥0∞) ^ m)).trans le_self_add
  have hDtop : D < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, by finiteness⟩, hCtop⟩
  refine ⟨D, hD, hDtop, ?_⟩
  intro d p _ f
  obtain ⟨hUpper, hTail⟩ := hcomparison m f
  let N := ‖f‖ₑ
  let W := eLpNorm (weightedModulus m s f) q scaleMeasure
  let B := eLpNorm (dyadicSample m s f) q Measure.count
  have hHead := dyadicSample_zero_le m s f
  have hB : B ≤ 2 ^ m * N + C * W :=
    (eLpNorm_count_le_head_add_tail _ hq).trans (add_le_add hHead hTail)
  change N + W ≤ D * (N + B) ∧ N + B ≤ D * (N + W)
  constructor
  · calc
      N + W ≤ N + C * B := add_le_add le_rfl hUpper
      _ ≤ (1 + C) * (N + B) := by
        rw [add_mul, one_mul]
        exact add_le_add le_self_add (mul_le_mul_right le_add_self _)
      _ ≤ D * (N + B) := mul_le_mul_left (add_le_add le_self_add (le_refl C)) _
  · calc
      N + B ≤ N + (2 ^ m * N + C * W) := add_le_add le_rfl hB
      _ = (1 + 2 ^ m) * N + C * W := by rw [add_mul, one_mul, add_assoc]
      _ ≤ (1 + 2 ^ m) * (N + W) + C * (N + W) :=
        add_le_add (mul_le_mul_right le_self_add _) (mul_le_mul_right le_add_self _)
      _ = D * (N + W) := (add_mul _ _ _).symm

end

end FourierAN06.Scales.HigherDifference
