import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DifferenceNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Dyadic discretization of the inhomogeneous Besov difference expression. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology Function

namespace AN06.FunctionSpaces

noncomputable section

open Specs.AN06.Fourier (Euclidean)

abbrev EuclideanLp := Specs.AN06.FunctionSpaces.EuclideanLp
abbrev translateLp := @Specs.AN06.FunctionSpaces.translateLp
abbrev translationModulus := @Specs.AN06.FunctionSpaces.translationModulus
abbrev differenceScaleMeasure := Specs.AN06.FunctionSpaces.differenceScaleMeasure
abbrev weightedTranslationModulus := @Specs.AN06.FunctionSpaces.weightedTranslationModulus
abbrev continuousDifferenceNorm := @Specs.AN06.FunctionSpaces.continuousDifferenceNorm
abbrev dyadicRadius := Specs.AN06.FunctionSpaces.dyadicRadius
abbrev dyadicDifferenceSample := @Specs.AN06.FunctionSpaces.dyadicDifferenceSample
abbrev dyadicDifferenceNorm := @Specs.AN06.FunctionSpaces.dyadicDifferenceNorm

variable {d : ℕ} {p : ℝ≥0∞}

theorem translateLp_ae (h : Euclidean d) (f : EuclideanLp d p) :
    translateLp h f =ᵐ[volume] fun x => f (x + h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)

theorem translationModulus_monotone (f : EuclideanLp d p) :
    Monotone (translationModulus f) := by
  intro a b hab
  refine iSup_le fun h => iSup_le fun hh => ?_
  exact le_iSup_of_le h (le_iSup (fun _ : ‖h‖ ≤ b => ‖translateLp h f - f‖ₑ) (hh.trans hab))

theorem weightedTranslationModulus_measurable (s : ℝ) (f : EuclideanLp d p) :
    Measurable (weightedTranslationModulus s f) := by
  refine Measurable.mul ?_ (translationModulus_monotone f).measurable
  exact (measurable_id.pow_const _).ennreal_ofReal

theorem translationModulus_le [Fact (1 ≤ p)] (f : EuclideanLp d p) (t : ℝ) :
    translationModulus f t ≤ 2 * ‖f‖ₑ := by
  refine iSup_le fun h => iSup_le fun _ => ?_
  have heq : ‖translateLp h f‖ₑ = ‖f‖ₑ := by
    rw [Lp.enorm_def, Lp.enorm_def]
    exact f.1.eLpNorm_compMeasurePreserving (measurePreserving_add_right volume h)
  simpa only [heq, two_mul] using (enorm_sub_le (a := translateLp h f) (b := f))

private theorem dyadicRadius_zero : dyadicRadius 0 = 1 := pow_zero _

private theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k := by
  exact pow_pos (by norm_num : 0 < (2 : ℝ)⁻¹) k

private theorem dyadicRadius_succ (k : ℕ) : dyadicRadius (k + 1) = dyadicRadius k / 2 :=
  (pow_succ _ _).trans (div_eq_mul_inv _ _).symm

private theorem dyadicRadius_strictAnti : StrictAnti dyadicRadius := by
  intro i j hij
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hij

private theorem dyadicRadius_le_one (k : ℕ) : dyadicRadius k ≤ 1 := by
  simpa only [dyadicRadius_zero] using dyadicRadius_strictAnti.antitone (Nat.zero_le k)

theorem dyadicDifferenceSample_eq (s : ℝ) (f : EuclideanLp d p) (k : ℕ) :
    dyadicDifferenceSample s f k =
      ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * s)) * translationModulus f (dyadicRadius k) := by
  have h : (dyadicRadius k) ^ (-s) = (2 : ℝ) ^ ((k : ℝ) * s) := by
    change ((2 : ℝ)⁻¹ ^ k) ^ (-s) = _
    rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)⁻¹), mul_neg,
      ← Real.rpow_neg_eq_inv_rpow, neg_neg]
  change ENNReal.ofReal ((dyadicRadius k) ^ (-s)) * translationModulus f (dyadicRadius k) = _
  rw [h]

private theorem dyadicDifferenceSample_zero_le [Fact (1 ≤ p)] (s : ℝ)
    (f : EuclideanLp d p) : dyadicDifferenceSample s f 0 ≤ 2 * ‖f‖ₑ := by
  simpa only [dyadicDifferenceSample_eq, Nat.cast_zero, zero_mul, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul, dyadicRadius_zero] using translationModulus_le f 1

private def dyadicInterval (k : ℕ) : Set ℝ := Ioc (dyadicRadius (k + 1)) (dyadicRadius k)

private theorem dyadicInterval_measurable (k : ℕ) : MeasurableSet (dyadicInterval k) :=
  measurableSet_Ioc

private theorem dyadicInterval_subset (k : ℕ) : dyadicInterval k ⊆ Ioc 0 1 :=
  fun _ ht => ⟨(dyadicRadius_pos (k + 1)).trans ht.1, ht.2.trans (dyadicRadius_le_one k)⟩

private theorem dyadicInterval_pairwiseDisjoint : Pairwise (Disjoint on dyadicInterval) := by
  apply Pairwise.of_lt
  intro i j hij
  refine Set.disjoint_left.mpr fun t hi hj => hi.1.not_ge ?_
  exact hj.2.trans (dyadicRadius_strictAnti.antitone (Nat.succ_le_of_lt hij))

private theorem iUnion_dyadicInterval : ⋃ k, dyadicInterval k = Ioc 0 1 := by
  refine Subset.antisymm (iUnion_subset dyadicInterval_subset) ?_
  intro t ht
  have hlim : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n, dyadicRadius n < t :=
    (hlim.eventually (eventually_lt_nhds ht.1)).exists
  have hn := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
      rw [h, dyadicRadius_zero] at hn
      exact (hn.not_ge ht.2).elim
  | succ k =>
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [h] at hn
      exact ⟨hn, le_of_not_gt (Nat.find_min hex (by rw [h]; exact Nat.lt_succ_self k))⟩

private theorem weight_dyadicRadius_succ_le (s : ℝ) (hs : s ≤ 1) (k : ℕ) :
    (dyadicRadius (k + 1)) ^ (-s) ≤ 2 * (dyadicRadius k) ^ (-s) := by
  have htwo : (2 : ℝ) ^ s ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs
  rw [dyadicRadius_succ, div_eq_mul_inv,
    Real.mul_rpow (dyadicRadius_pos k).le (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
    ← Real.rpow_neg_eq_inv_rpow, neg_neg, mul_comm ((dyadicRadius k) ^ (-s))]
  exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (dyadicRadius_pos k).le _)

private theorem dyadicInterval_bounds (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (f : EuclideanLp d p) {k : ℕ} {t : ℝ} (ht : t ∈ dyadicInterval k) :
    dyadicDifferenceSample s f (k + 1) ≤ 2 * weightedTranslationModulus s f t ∧
    weightedTranslationModulus s f t ≤ 2 * dyadicDifferenceSample s f k := by
  have htpos : 0 < t := (dyadicRadius_pos (k + 1)).trans ht.1
  have hleft : (dyadicRadius k) ^ (-s) ≤ t ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos htpos ht.2 (neg_nonpos.mpr hs)
  have hright : t ^ (-s) ≤ (dyadicRadius (k + 1)) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (dyadicRadius_pos _) ht.1.le (neg_nonpos.mpr hs)
  have scale (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal (2 * x) = 2 * ENNReal.ofReal x := by
    rw [ENNReal.ofReal_mul' hx]
    norm_num
  have hweight := weight_dyadicRadius_succ_le s hs' k
  constructor
  · calc
      dyadicDifferenceSample s f (k + 1)
          ≤ ENNReal.ofReal (2 * t ^ (-s)) * translationModulus f t :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hweight.trans (mul_le_mul_of_nonneg_left hleft
          (by norm_num)))) (translationModulus_monotone f ht.1.le)
      _ = 2 * weightedTranslationModulus s f t := by
        rw [scale _ (Real.rpow_nonneg htpos.le _), mul_assoc]; rfl
  · calc
      weightedTranslationModulus s f t
          ≤ ENNReal.ofReal (2 * (dyadicRadius k) ^ (-s)) * translationModulus f (dyadicRadius k) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hright.trans hweight))
          (translationModulus_monotone f ht.2)
      _ = 2 * dyadicDifferenceSample s f k := by
        rw [scale _ (Real.rpow_nonneg (dyadicRadius_pos k).le _), mul_assoc]; rfl

/-- The measure of each dyadic interval is between one half and one. -/
private theorem dyadicInterval_measure_bounds (k : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ≤ differenceScaleMeasure (dyadicInterval k) ∧
    differenceScaleMeasure (dyadicInterval k) ≤ 1 := by
  have hm : differenceScaleMeasure (dyadicInterval k) =
      ∫⁻ t in dyadicInterval k, ENNReal.ofReal t⁻¹ ∂(volume : Measure ℝ) := by
    change ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity _ (dyadicInterval k) = _
    rw [restrict_Ioo_eq_restrict_Ioc, withDensity_apply _ (dyadicInterval_measurable k),
      Measure.restrict_restrict_of_subset (dyadicInterval_subset k)]
  have hvol : volume (dyadicInterval k) = ENNReal.ofReal (dyadicRadius k / 2) := by
    change volume (Ioc (dyadicRadius (k + 1)) (dyadicRadius k)) = _
    rw [Real.volume_Ioc, dyadicRadius_succ]
    congr 1
    ring
  have hlo : (∫⁻ _ in dyadicInterval k, ENNReal.ofReal (dyadicRadius k)⁻¹
      ∂(volume : Measure ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
    rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul (inv_nonneg.mpr (dyadicRadius_pos k).le)]
    have heq : (dyadicRadius k)⁻¹ * (dyadicRadius k / 2) = (2 : ℝ)⁻¹ := by
      field_simp [(dyadicRadius_pos k).ne']
    rw [heq, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hhi : (∫⁻ _ in dyadicInterval k, ENNReal.ofReal (dyadicRadius (k + 1))⁻¹
      ∂(volume : Measure ℝ)) = 1 := by
    have hhalf : 0 < dyadicRadius k / 2 := div_pos (dyadicRadius_pos k) (by norm_num)
    rw [setLIntegral_const, hvol, dyadicRadius_succ,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hhalf.le), inv_mul_cancel₀ hhalf.ne', ENNReal.ofReal_one]
  constructor
  · rw [hm, ← hlo]
    refine setLIntegral_mono' (dyadicInterval_measurable k) fun t ht => ?_
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ ((dyadicRadius_pos (k + 1)).trans ht.1) ht.2)
  · rw [hm, ← hhi]
    refine setLIntegral_mono' (dyadicInterval_measurable k) fun t ht => ?_
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (dyadicRadius_pos (k + 1)) ht.1.le)

private theorem lintegral_dyadicIntervals (g : ℝ → ℝ≥0∞) :
    ∫⁻ t, g t ∂differenceScaleMeasure =
      ∑' k, ∫⁻ t in dyadicInterval k, g t ∂differenceScaleMeasure := by
  have h : differenceScaleMeasure.restrict (Ioc 0 1) = differenceScaleMeasure := by
    change (((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity _).restrict (Ioc 0 1) =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).withDensity _
    rw [restrict_withDensity measurableSet_Ioc, restrict_Ioo_eq_restrict_Ioc,
      Measure.restrict_restrict_of_subset Subset.rfl]
  calc
    ∫⁻ t, g t ∂differenceScaleMeasure = ∫⁻ t in Ioc 0 1, g t ∂differenceScaleMeasure := by rw [h]
    _ = _ := by
      rw [← iUnion_dyadicInterval]
      exact lintegral_iUnion dyadicInterval_measurable dyadicInterval_pairwiseDisjoint g

private theorem dyadicInterval_integral_bounds (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (f : EuclideanLp d p) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    dyadicDifferenceSample s f (k + 1) ^ r ≤
      (2 * (2 : ℝ≥0∞) ^ r) *
        (∫⁻ t in dyadicInterval k, weightedTranslationModulus s f t ^ r
          ∂differenceScaleMeasure) ∧
    (∫⁻ t in dyadicInterval k, weightedTranslationModulus s f t ^ r
      ∂differenceScaleMeasure) ≤ (2 : ℝ≥0∞) ^ r * dyadicDifferenceSample s f k ^ r := by
  let g (t : ℝ) := weightedTranslationModulus s f t ^ r
  let c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ r
  have hg : Measurable g := (weightedTranslationModulus_measurable s f).pow_const _
  have hupper (t : ℝ) (ht : t ∈ dyadicInterval k) :
      g t ≤ c * dyadicDifferenceSample s f k ^ r := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr]
    exact ENNReal.rpow_le_rpow (dyadicInterval_bounds s hs hs' f ht).2 hr
  have hlower (t : ℝ) (ht : t ∈ dyadicInterval k) :
      dyadicDifferenceSample s f (k + 1) ^ r ≤ c * g t := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr]
    exact ENNReal.rpow_le_rpow (dyadicInterval_bounds s hs hs' f ht).1 hr
  have hmass := dyadicInterval_measure_bounds k
  constructor
  · let a := dyadicDifferenceSample s f (k + 1) ^ r
    have h : a * (2 : ℝ≥0∞)⁻¹ ≤
        c * (∫⁻ t in dyadicInterval k, g t ∂differenceScaleMeasure) := calc
      a * (2 : ℝ≥0∞)⁻¹ ≤ a * differenceScaleMeasure (dyadicInterval k) :=
        mul_le_mul_right hmass.1 _
      _ = ∫⁻ _ in dyadicInterval k, a ∂differenceScaleMeasure := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in dyadicInterval k, c * g t ∂differenceScaleMeasure :=
        setLIntegral_mono' (dyadicInterval_measurable k) hlower
      _ = _ := lintegral_const_mul c hg
    calc
      a = (a * (2 : ℝ≥0∞)⁻¹) * 2 :=
        (ENNReal.inv_mul_cancel_right (by norm_num) (by simp)).symm
      _ ≤ (c * (∫⁻ t in dyadicInterval k, g t ∂differenceScaleMeasure)) * 2 :=
        mul_le_mul_left h _
      _ = _ := by change _ = (2 * c) * _; ac_rfl
  · calc
      ∫⁻ t in dyadicInterval k, g t ∂differenceScaleMeasure
        ≤ ∫⁻ _ in dyadicInterval k, c * dyadicDifferenceSample s f k ^ r ∂differenceScaleMeasure :=
          setLIntegral_mono' (dyadicInterval_measurable k) hupper
      _ = (c * dyadicDifferenceSample s f k ^ r) * differenceScaleMeasure (dyadicInterval k) :=
        setLIntegral_const _ _
      _ ≤ c * dyadicDifferenceSample s f k ^ r := by
        simpa only [mul_one] using mul_le_mul_right hmass.2 (c * dyadicDifferenceSample s f k ^ r)

private theorem add_le_mul_add {a b c C : ℝ≥0∞} (h : b ≤ C * (a + c)) :
    a + b ≤ (1 + C) * (a + c) := by
  rw [add_mul, one_mul]
  exact add_le_add le_self_add h

private theorem norm_comparison_finite [Fact (1 ≤ p)] (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ∞) (f : EuclideanLp d p) :
    continuousDifferenceNorm s q f ≤ 7 * dyadicDifferenceNorm s q f ∧
    dyadicDifferenceNorm s q f ≤ 7 * continuousDifferenceNorm s q f := by
  let r := q.toReal
  have hr1 : 1 ≤ r := by simpa only [r, ENNReal.toReal_one] using ENNReal.toReal_mono hqtop hq
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let N := ‖f‖ₑ
  let b := dyadicDifferenceSample s f
  let g (t : ℝ) := weightedTranslationModulus s f t ^ r
  let I := ∫⁻ t, g t ∂differenceScaleMeasure
  let S := ∑' k, b k ^ r
  let A := N + I ^ r⁻¹
  let c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ r
  have hI : I ≤ c * S := by
    calc
      I = ∑' k, ∫⁻ t in dyadicInterval k, g t ∂differenceScaleMeasure := lintegral_dyadicIntervals g
      _ ≤ ∑' k, c * b k ^ r :=
        ENNReal.tsum_le_tsum fun k => (dyadicInterval_integral_bounds s hs hs' f hr.le k).2
      _ = c * S := ENNReal.tsum_mul_left
  -- The lower interval bound controls the tail. The initial sample uses the base norm.
  have htail : (∑' k, b (k + 1) ^ r) ≤ (2 * c) * I := by
    calc
      ∑' k, b (k + 1) ^ r
        ≤ ∑' k, (2 * c) * (∫⁻ t in dyadicInterval k, g t ∂differenceScaleMeasure) :=
          ENNReal.tsum_le_tsum fun k => (dyadicInterval_integral_bounds s hs hs' f hr.le k).1
      _ = (2 * c) * I := by rw [ENNReal.tsum_mul_left, ← lintegral_dyadicIntervals g]
  have hS : S ≤ (2 * N) ^ r + (2 * c) * I := by
    have hhead := ENNReal.rpow_le_rpow (dyadicDifferenceSample_zero_le s f) hr.le
    exact (tsum_eq_zero_add' ENNReal.summable).trans_le (add_le_add hhead htail)
  have hA : I ≤ A ^ r := calc
    I = (I ^ r⁻¹) ^ r := (ENNReal.rpow_inv_rpow hr.ne' _).symm
    _ ≤ A ^ r := ENNReal.rpow_le_rpow le_add_self hr.le
  have hbase : N ≤ A := le_self_add
  have hThree : (3 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) ^ r := by
    simpa only [ENNReal.rpow_one] using
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 3) hr1
  have hSA : S ≤ (6 * A) ^ r := calc
    S ≤ (2 * N) ^ r + (2 * c) * I := hS
    _ ≤ (2 * A) ^ r + (2 * c) * A ^ r :=
      add_le_add (ENNReal.rpow_le_rpow (mul_le_mul_right hbase _) hr.le) (mul_le_mul_right hA _)
    _ = (3 * c) * A ^ r := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
      change c * A ^ r + (2 * c) * A ^ r = _
      rw [← add_mul, ← one_add_mul, show (1 + 2 : ℝ≥0∞) = 3 by norm_num]
    _ ≤ ((3 : ℝ≥0∞) ^ r * c) * A ^ r :=
      mul_le_mul_left (mul_le_mul_left hThree _) _
    _ = (6 * A) ^ r := by
      change ((3 : ℝ≥0∞) ^ r * (2 : ℝ≥0∞) ^ r) * A ^ r = _
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        show (3 * 2 : ℝ≥0∞) = 6 by norm_num]
  have hrootI : I ^ r⁻¹ ≤ 2 * S ^ r⁻¹ := by
    apply (ENNReal.rpow_inv_le_iff hr).mpr
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.rpow_inv_rpow hr.ne']
    exact hI
  have hrootS : S ^ r⁻¹ ≤ 6 * A := (ENNReal.rpow_inv_le_iff hr).mpr hSA
  simp only [continuousDifferenceNorm, dyadicDifferenceNorm,
    Specs.AN06.FunctionSpaces.continuousDifferenceNorm,
    Specs.AN06.FunctionSpaces.dyadicDifferenceNorm, ite_eq_right hqtop]
  change N + I ^ r⁻¹ ≤ 7 * (N + S ^ r⁻¹) ∧ N + S ^ r⁻¹ ≤ 7 * A
  constructor
  · refine (add_le_mul_add (hrootI.trans (mul_le_mul_right le_add_self _))).trans ?_
    exact mul_le_mul_left (by norm_num : (1 + 2 : ℝ≥0∞) ≤ 7) _
  · simpa only [show (1 + 6 : ℝ≥0∞) = 7 by norm_num] using add_le_mul_add hrootS

private theorem norm_comparison_top [Fact (1 ≤ p)] (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (f : EuclideanLp d p) :
    continuousDifferenceNorm s ∞ f ≤ 7 * dyadicDifferenceNorm s ∞ f ∧
    dyadicDifferenceNorm s ∞ f ≤ 7 * continuousDifferenceNorm s ∞ f := by
  let N := ‖f‖ₑ
  let U := ⨆ t : Ioo (0 : ℝ) 1, weightedTranslationModulus s f t
  let V := ⨆ k : ℕ, dyadicDifferenceSample s f k
  have hU : U ≤ 2 * V := by
    refine iSup_le fun t => ?_
    have ht : (t : ℝ) ∈ ⋃ k, dyadicInterval k := by
      rw [iUnion_dyadicInterval]
      exact Ioo_subset_Ioc_self t.property
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht
    exact (dyadicInterval_bounds s hs hs' f hk).2.trans
      (mul_le_mul_right (le_iSup (dyadicDifferenceSample s f) k) _)
  have hV : V ≤ 2 * (N + U) := by
    refine iSup_le fun k => ?_
    cases k with
    | zero => exact (dyadicDifferenceSample_zero_le s f).trans (mul_le_mul_right le_self_add _)
    | succ k =>
        have ht : dyadicRadius (k + 1) ∈ Ioo 0 1 :=
          ⟨dyadicRadius_pos _, (dyadicRadius_strictAnti (Nat.zero_lt_succ k)).trans_le
            dyadicRadius_zero.le⟩
        have hb : dyadicDifferenceSample s f (k + 1) ≤ U :=
          le_iSup (fun t : Ioo (0 : ℝ) 1 => weightedTranslationModulus s f t) ⟨_, ht⟩
        exact hb.trans (le_add_self.trans (le_mul_of_one_le_left' (by norm_num)))
  simp only [continuousDifferenceNorm, dyadicDifferenceNorm,
    Specs.AN06.FunctionSpaces.continuousDifferenceNorm,
    Specs.AN06.FunctionSpaces.dyadicDifferenceNorm]
  change N + U ≤ 7 * (N + V) ∧ N + V ≤ 7 * (N + U)
  constructor
  · exact (add_le_mul_add (hU.trans (mul_le_mul_right le_add_self _))).trans
      (mul_le_mul_left (by norm_num : (1 + 2 : ℝ≥0∞) ≤ 7) _)
  · exact (add_le_mul_add hV).trans (mul_le_mul_left (by norm_num : (1 + 2 : ℝ≥0∞) ≤ 7) _)

/-- The continuous and sampled expressions are comparable uniformly in the dimension
and in both exponents, including infinity. -/
theorem continuous_dyadic_differenceNorm (s : ℝ) (q : ℝ≥0∞)
    (hs : 0 < s) (hs' : s < 1) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0∞, 1 ≤ C ∧ C < ∞ ∧
      ∀ {d : ℕ} {p : ℝ≥0∞}, 1 ≤ p → ∀ f : EuclideanLp d p,
        continuousDifferenceNorm s q f ≤ C * dyadicDifferenceNorm s q f ∧
        dyadicDifferenceNorm s q f ≤ C * continuousDifferenceNorm s q f := by
  refine ⟨7, by norm_num, by simp, ?_⟩
  intro d p hp f
  let : Fact (1 ≤ p) := ⟨hp⟩
  rcases eq_or_ne q ∞ with rfl | hqtop
  · exact norm_comparison_top s hs.le hs'.le f
  · exact norm_comparison_finite s hs.le hs'.le hq hqtop f

end

end AN06.FunctionSpaces
