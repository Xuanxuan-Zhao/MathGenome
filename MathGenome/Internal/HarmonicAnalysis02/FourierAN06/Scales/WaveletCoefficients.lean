import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.WaveletCoefficients
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MeyerSystem
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Dyadic
import Mathlib.Analysis.MeanInequalitiesPow

/-! Wavelet coefficient arrays and their norms. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open FourierAN06.Meyer.Spec
  (BinaryType Translation WaveletType HomogeneousIndex InhomogeneousIndex)
open AN06.Geometry (standard_isDyadicGrid)
open Specs.FourierAN06.Scales (dyadicWeight)


abbrev InhomogeneousLevelType := @Specs.FourierAN06.Scales.InhomogeneousLevelType
abbrev inhomogeneousLevelIndex := @Specs.FourierAN06.Scales.inhomogeneousLevelIndex
abbrev homogeneousWavelet := @Specs.FourierAN06.Scales.homogeneousWavelet
abbrev inhomogeneousWavelet := @Specs.FourierAN06.Scales.inhomogeneousWavelet
abbrev homogeneousMomentWavelet := @Specs.FourierAN06.Scales.homogeneousMomentWavelet
abbrev homogeneousMomentCoefficients := @Specs.FourierAN06.Scales.homogeneousMomentCoefficients
abbrev homogeneousCoefficients := @Specs.FourierAN06.Scales.homogeneousCoefficients
abbrev inhomogeneousCoefficients := @Specs.FourierAN06.Scales.inhomogeneousCoefficients
abbrev homogeneousSlice := @Specs.FourierAN06.Scales.homogeneousSlice
abbrev inhomogeneousSlice := @Specs.FourierAN06.Scales.inhomogeneousSlice
abbrev waveletCube := @Specs.FourierAN06.Scales.waveletCube
abbrev coefficientStep := @Specs.FourierAN06.Scales.coefficientStep
abbrev homogeneousCoefficientStep := @Specs.FourierAN06.Scales.homogeneousCoefficientStep
abbrev inhomogeneousCoefficientStep := @Specs.FourierAN06.Scales.inhomogeneousCoefficientStep
abbrev coefficientSequenceNorm := @Specs.FourierAN06.Scales.coefficientSequenceNorm
abbrev coefficientBesovExpression := @Specs.FourierAN06.Scales.coefficientBesovExpression
abbrev coefficientTriebelLizorkinExpression := @Specs.FourierAN06.Scales.coefficientTriebelLizorkinExpression
abbrev homogeneousBesovCoefficientNorm := @Specs.FourierAN06.Scales.homogeneousBesovCoefficientNorm
abbrev inhomogeneousBesovCoefficientNorm := @Specs.FourierAN06.Scales.inhomogeneousBesovCoefficientNorm
abbrev homogeneousTriebelLizorkinCoefficientNorm := @Specs.FourierAN06.Scales.homogeneousTriebelLizorkinCoefficientNorm
abbrev inhomogeneousTriebelLizorkinCoefficientNorm := @Specs.FourierAN06.Scales.inhomogeneousTriebelLizorkinCoefficientNorm
abbrev besovArrayExpression := @Specs.FourierAN06.Scales.besovArrayExpression
abbrev homogeneousBesovArrayNorm := @Specs.FourierAN06.Scales.homogeneousBesovArrayNorm
abbrev inhomogeneousBesovArrayNorm := @Specs.FourierAN06.Scales.inhomogeneousBesovArrayNorm

theorem inhomogeneousLevelIndex_injective :
    Specs.FourierAN06.Scales.inhomogeneousLevelIndexInjectiveType := by
  classical
  rintro d j ⟨ε, k⟩ ⟨η, l⟩ h
  change inhomogeneousLevelIndex j ε k = inhomogeneousLevelIndex j η l at h
  unfold inhomogeneousLevelIndex Specs.FourierAN06.Scales.inhomogeneousLevelIndex at h
  split at h <;> split at h
  · exact Prod.ext (Subtype.ext (by trans (fun _ => false) <;> aesop)) (Sum.inl.inj h)
  · cases h
  · cases h
  · obtain ⟨hε, hk⟩ := Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2
    have hval : ε.val = η.val := congrArg (fun t : WaveletType d => t.val) hε
    exact Prod.ext (Subtype.ext hval) hk

private theorem dyadicSchwartz_real {d : ℕ} {u : Schwartz d}
    (hu : ∀ x, (u x).im = 0) (j : ℤ) (k : Translation d) (x : Euclidean d) :
    (Meyer.Spec.dyadicSchwartz j k u x).im = 0 := by
  rw [Meyer.dyadicSchwartz_apply, Complex.real_smul, Complex.mul_im]
  simp [hu]

theorem homogeneousWavelet_real :
    Specs.FourierAN06.Scales.homogeneousWaveletRealType := by
  intro d φ ψ U V h i x
  exact dyadicSchwartz_real (h.tensor_real i.2.1) i.1 i.2.2 x

theorem inhomogeneousWavelet_real :
    Specs.FourierAN06.Scales.inhomogeneousWaveletRealType := by
  intro d φ ψ U V h i x
  cases i with
  | inl k => exact dyadicSchwartz_real (h.tensor_real _) 0 k x
  | inr ik =>
      rcases ik with ⟨j, ε, k⟩
      exact dyadicSchwartz_real (h.tensor_real ε) j k x

theorem homogeneousCoefficients_mk :
    Specs.FourierAN06.Scales.homogeneousCoefficientsMkType := by
  intro d φ ψ U V h T i
  rfl

theorem mem_waveletCube : Specs.FourierAN06.Scales.memWaveletCubeType := by
  intro d j k x
  exact AN06.Geometry.mem_standardDyadicCube (-j, k) x

theorem measurableSet_waveletCube : Specs.FourierAN06.Scales.measurableSetWaveletCubeType := by
  intro d j k
  exact AN06.Geometry.measurableSet_dyadicBox _

theorem waveletCube_partition : Specs.FourierAN06.Scales.waveletCubePartitionType := by
  intro d j x
  obtain ⟨⟨l, k⟩, ⟨hl, hx⟩, hu⟩ := (standard_isDyadicGrid d).partition (-j) x
  change l = -j at hl
  subst l
  refine ⟨k, hx, fun k' hx' => ?_⟩
  exact congrArg Prod.snd (hu (-j, k') ⟨rfl, hx'⟩)

private theorem dyadicWeight_add (s t : ℝ) (j : ℤ) :
    dyadicWeight (s + t) j = dyadicWeight s j * dyadicWeight t j := by
  unfold Specs.FourierAN06.Scales.dyadicWeight
  rw [mul_add, Real.rpow_add (by norm_num), ENNReal.ofReal_mul (by positivity)]

private theorem dyadicWeight_rpow (s r : ℝ) (j : ℤ) :
    (dyadicWeight s j) ^ r = dyadicWeight (s * r) j := by
  unfold Specs.FourierAN06.Scales.dyadicWeight
  rw [ENNReal.ofReal_rpow_of_pos (x := (2 : ℝ) ^ ((j : ℝ) * s)) (p := r) (by positivity),
    ← Real.rpow_mul (by norm_num), mul_assoc]

theorem waveletCube_volume : Specs.FourierAN06.Scales.waveletCubeVolumeType := by
  intro d j k
  unfold Specs.FourierAN06.Scales.waveletCube
  rw [AN06.Geometry.volume_dyadicBox]
  change ENNReal.ofReal (1 * (2 : ℝ) ^ (-j)) ^ d = dyadicWeight (-(d : ℝ)) j
  rw [one_mul]
  unfold Specs.FourierAN06.Scales.dyadicWeight
  rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_intCast,
    ← Real.rpow_mul_natCast (by norm_num)]
  congr 2
  push_cast
  ring

theorem coefficientStep_apply : Specs.FourierAN06.Scales.coefficientStepApplyType := by
  classical
  intro d ε _ j a k x hx
  obtain ⟨l, hl, huniq⟩ := waveletCube_partition j x
  unfold Specs.FourierAN06.Scales.coefficientStep
  rw [tsum_eq_single k]
  · exact indicator_of_mem hx _
  · intro m hm
    exact indicator_of_notMem (fun h => hm ((huniq m h).trans (huniq k hx).symm)) _

theorem coefficientStep_measurable : Specs.FourierAN06.Scales.coefficientStepMeasurableType := by
  intro d ε _ j a
  unfold Specs.FourierAN06.Scales.coefficientStep
  exact Measurable.tsum fun k => measurable_const.indicator (measurableSet_waveletCube j k)

theorem coefficientSequenceNorm_eq_eLpNorm_count :
    Specs.FourierAN06.Scales.coefficientSequenceNormEqCountType := by
  intro ι _ _ _ p a hp hp'
  have ha : Measurable a := measurable_of_countable a
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp'.ne ha.aestronglyMeasurable,
    lintegral_count]
  simp [Specs.FourierAN06.Scales.coefficientSequenceNorm, one_div]

theorem coefficientStep_eLpNorm : Specs.FourierAN06.Scales.coefficientStepLpType := by
  classical
  intro d ε _ j a p hp hp'
  let A := dyadicWeight ((d : ℝ) / 2) j
  let B := dyadicWeight (-(d : ℝ)) j
  let b (k : Translation d) : ℝ≥0∞ := ∑ e, ‖a e k‖ₑ
  let r := p.toReal
  have hr : 0 < r := ENNReal.toReal_pos hp hp'.ne
  have hpower (x : Euclidean d) :
      coefficientStep j a x ^ r =
        ∑' k, (waveletCube j k).indicator (fun _ => (A * b k) ^ r) x := by
    obtain ⟨k, hk, hunique⟩ := waveletCube_partition j x
    have happ : coefficientStep j a x = A * b k := coefficientStep_apply j a hk
    rw [happ, tsum_eq_single k]
    · exact (indicator_of_mem hk (fun _ : Euclidean d => (A * b k) ^ r)).symm
    · intro l hl
      exact indicator_of_notMem (fun h => hl (hunique l h)) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp'.ne
    (coefficientStep_measurable j a).aestronglyMeasurable]
  simp only [enorm_eq_self, one_div]
  change (∫⁻ x, coefficientStep j a x ^ r) ^ r⁻¹ = _
  simp_rw [hpower]
  rw [lintegral_tsum (fun k =>
    (measurable_const.indicator (measurableSet_waveletCube j k)).aemeasurable)]
  have hIntegral (k : Translation d) :
      (∫⁻ x : Euclidean d, (waveletCube j k).indicator (fun _ => (A * b k) ^ r) x) =
        (A ^ r * B) * b k ^ r := by
    have hs : MeasurableSet (waveletCube j k) := measurableSet_waveletCube j k
    have hv : volume (waveletCube j k) = B := waveletCube_volume j k
    rw [lintegral_indicator_const hs, hv, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    ac_rfl
  simp_rw [hIntegral, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le),
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
  change (dyadicWeight ((d : ℝ) / 2) j * dyadicWeight (-(d : ℝ)) j ^ r⁻¹) *
      coefficientSequenceNorm p b = _
  rw [dyadicWeight_rpow, ← dyadicWeight_add]
  congr 2
  simp [r, div_eq_mul_inv, sub_eq_add_neg]

private theorem sequenceNorm_mono {ι : Type*} (p : ℝ≥0∞) {f g : ι → ℝ≥0∞}
    (h : ∀ i, f i ≤ g i) : coefficientSequenceNorm p f ≤ coefficientSequenceNorm p g :=
  ENNReal.rpow_le_rpow
    (ENNReal.tsum_le_tsum fun i => ENNReal.rpow_le_rpow (h i) ENNReal.toReal_nonneg)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

private theorem sequenceNorm_mul {ι : Type*} (p : ℝ≥0∞) (hp : 0 < p.toReal)
    (c : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    coefficientSequenceNorm p (fun i => c * f i) = c * coefficientSequenceNorm p f := by
  unfold coefficientSequenceNorm Specs.FourierAN06.Scales.coefficientSequenceNorm
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.tsum_mul_left,
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

private theorem finite_sequenceNorm_le_sum {ε : Type*} [Fintype ε] (p : ℝ≥0∞)
    (hp : 1 ≤ p.toReal) (f : ε → ℝ≥0∞) :
    coefficientSequenceNorm p f ≤ ∑ e, f e := by
  classical
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
  have h (s : Finset ε) : ∑ e ∈ s, f e ^ p.toReal ≤ (∑ e ∈ s, f e) ^ p.toReal := by
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hp0]
    | @insert e s he ih =>
        simp only [Finset.sum_insert he]
        exact (add_le_add_right ih _).trans (ENNReal.add_rpow_le_rpow_add _ _ hp)
  change (∑' e, f e ^ p.toReal) ^ p.toReal⁻¹ ≤ _
  rw [tsum_fintype]
  refine (ENNReal.rpow_le_rpow (h Finset.univ) (inv_nonneg.mpr hp0.le)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one]

private theorem sum_le_card_mul_sequenceNorm {ε : Type*} [Fintype ε] (p : ℝ≥0∞)
    (hp : 0 < p.toReal) (f : ε → ℝ≥0∞) :
    ∑ e, f e ≤ (Fintype.card ε : ℝ≥0∞) * coefficientSequenceNorm p f := by
  calc
    ∑ e, f e ≤ ∑ _ : ε, coefficientSequenceNorm p f := by
      refine Finset.sum_le_sum fun e _ => ?_
      change f e ≤ (∑' i, f i ^ p.toReal) ^ p.toReal⁻¹
      exact (ENNReal.le_rpow_inv_iff hp).mpr (ENNReal.le_tsum (f := fun i => f i ^ p.toReal) e)
    _ = _ := by simp

private theorem sequenceNorm_prod {ε κ : Type*} (p : ℝ≥0∞) (hp : 0 < p.toReal)
    (f : ε → κ → ℝ≥0∞) :
    coefficientSequenceNorm p (fun k => coefficientSequenceNorm p (fun e => f e k)) =
      coefficientSequenceNorm p (fun i : ε × κ => f i.1 i.2) := by
  unfold coefficientSequenceNorm Specs.FourierAN06.Scales.coefficientSequenceNorm
  simp only [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  rw [ENNReal.tsum_prod' (f := fun i : ε × κ => f i.1 i.2 ^ p.toReal),
    ENNReal.tsum_comm (f := fun k e => f e k ^ p.toReal)]

private theorem besovArrayExpression_comparison {d : ℕ} {ι : Type*} {ε : ι → Type*}
    [∀ j, Fintype (ε j)] (level : ι → ℤ) (s : ℝ) (p q : ℝ≥0∞)
    (hp : 1 ≤ p) (hp' : p < ∞) (hq : 1 ≤ q) (hq' : q < ∞)
    (a : (j : ι) → ε j → Translation d → ℂ)
    (hcard : ∀ j, Fintype.card (ε j) ≤ 2 ^ d) :
    let A := besovArrayExpression level s p q a
    let B := coefficientBesovExpression level s p q (fun j => coefficientStep (level j) (a j))
    A ≤ B ∧ B ≤ (2 : ℝ≥0∞) ^ d * A := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq'.ne
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp'.ne hp
  have hpr : 0 < p.toReal := zero_lt_one.trans_le hp1
  let w (j : ι) := dyadicWeight (s + (d : ℝ) / 2 - (d : ℝ) / p.toReal) (level j)
  let flat (j : ι) := coefficientSequenceNorm p (fun i : ε j × Translation d => ‖a j i.1 i.2‖ₑ)
  let grouped (j : ι) := coefficientSequenceNorm p (fun k => ∑ e, ‖a j e k‖ₑ)
  have hB : coefficientBesovExpression level s p q (fun j => coefficientStep (level j) (a j)) =
      coefficientSequenceNorm q (fun j => w j * grouped j) := by
    unfold coefficientBesovExpression Specs.FourierAN06.Scales.coefficientBesovExpression
    congr 1
    funext j
    rw [coefficientStep_eLpNorm (level j) (a j) p hp0 hp', ← mul_assoc,
      ← dyadicWeight_add]
    change dyadicWeight (s + ((d : ℝ) / 2 - (d : ℝ) / p.toReal)) (level j) * grouped j =
      w j * grouped j
    simp only [w, add_sub_assoc]
  have hflat (j : ι) :
      coefficientSequenceNorm p (fun k => coefficientSequenceNorm p (fun e => ‖a j e k‖ₑ)) =
        flat j :=
    sequenceNorm_prod p hpr (fun e k => ‖a j e k‖ₑ)
  have hlower (j : ι) : flat j ≤ grouped j := by
    rw [← hflat j]
    exact sequenceNorm_mono p fun k => finite_sequenceNorm_le_sum p hp1 _
  have hupper (j : ι) : grouped j ≤ (2 : ℝ≥0∞) ^ d * flat j := by
    rw [← hflat j, ← sequenceNorm_mul p hpr]
    refine sequenceNorm_mono p fun k => (sum_le_card_mul_sequenceNorm p hpr _).trans ?_
    have hc : (Fintype.card (ε j) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ d := by
      exact_mod_cast hcard j
    gcongr
  dsimp only
  rw [hB]
  change coefficientSequenceNorm q (fun j => w j * flat j) ≤ _ ∧
    _ ≤ (2 : ℝ≥0∞) ^ d * coefficientSequenceNorm q (fun j => w j * flat j)
  constructor
  · apply sequenceNorm_mono q
    intro j
    gcongr
    exact hlower j
  · rw [← sequenceNorm_mul q hq0]
    apply sequenceNorm_mono q
    intro j
    calc
      w j * grouped j ≤ w j * ((2 : ℝ≥0∞) ^ d * flat j) := by
        gcongr
        exact hupper j
      _ = _ := by ac_rfl

private theorem card_binaryType (d : ℕ) : Fintype.card (BinaryType d) = 2 ^ d := by
  simp [Meyer.Spec.BinaryType]

theorem homogeneousBesovArrayNorm_comparison :
    Specs.FourierAN06.Scales.homogeneousBesovArrayComparisonType := by
  intro d s p q hp hp' hq hq' a
  refine besovArrayExpression_comparison id s p q hp hp' hq hq' (homogeneousSlice a) fun j => ?_
  rw [← card_binaryType d]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem inhomogeneousBesovArrayNorm_comparison :
    Specs.FourierAN06.Scales.inhomogeneousBesovArrayComparisonType := by
  intro d s p q hp hp' hq hq' a
  refine besovArrayExpression_comparison (fun j : ℕ => (j : ℤ)) s p q hp hp' hq hq'
    (inhomogeneousSlice a) fun j => ?_
  rw [← card_binaryType d]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

end FourierAN06.Scales
