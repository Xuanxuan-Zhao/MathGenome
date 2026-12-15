import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineLargeCorrelation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecover
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePhaseAverage
import Batteries.Tactic.OpenPrivate
import Mathlib.NumberTheory.Bertrand

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace OrdinaryV89.AffineLargeCorrelation

open AffineRecords AffineModelSpec AffinePredictionSpec AffineFieldsSpec
open AffineLargeCorrelationSpec
open CodingRowsSpec (rowIndices rowAverage intervalAverage)

open private norm_weight factor_bound factor_measurable factor projected_aestronglyMeasurable rowEvent
  measurable_rowEvent mem_rowEvent from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecover
open private prefix_ac prefix_shift from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

variable {k : ℕ} {v : Factors k} {Aux : Type} [MeasurableSpace Aux]
  {A : Model v} {d : CorrelationData k} {B : ℕ} {P J : ℕ+} {ν : Measure Aux}

private theorem norm_prod_sub_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖(∏ j ∈ S, a j) - ∏ j ∈ S, b j‖ ≤ ∑ j ∈ S, ‖a j - b j‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    rw [show a j * (∏ l ∈ S, a l) - b j * (∏ l ∈ S, b l) =
        (a j - b j) * (∏ l ∈ S, b l) +
        a j * ((∏ l ∈ S, a l) - (∏ l ∈ S, b l)) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add
      (mul_le_of_le_one_right (norm_nonneg _) (by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun l _ => hb l)))
      ((mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans ih)

private abbrev inWord (L : ℕ) (z : ℤ) : Prop := 0 ≤ z ∧ z < (L : ℤ)

private theorem toNat_lt_of_inWord {L : ℕ} {z : ℤ} (hz : inWord L z) :
    z.toNat < L := by
  unfold inWord at hz
  omega

private def outside (L : ℕ) (s : ℤ) : Finset (Fin L) :=
  Finset.univ.filter (fun i => ¬ inWord L ((i.val : ℤ) + s))

private theorem outside_card (L : ℕ) (s : ℤ) : (outside L s).card ≤ s.natAbs := by
  classical
  by_cases hs : 0 ≤ s
  · refine (Finset.card_le_card_of_injOn (fun i : Fin L => L - 1 - i.val)
      (t := Finset.range s.natAbs) ?_ ?_).trans_eq (Finset.card_range _)
    · intro i hi
      change i ∈ outside L s at hi
      have h := (Finset.mem_filter.mp hi).2
      have hi' := i.isLt
      unfold inWord at h
      apply Finset.mem_range.mpr
      change L - 1 - i.val < s.natAbs
      omega
    · intro i hi j hj hij
      have hi' := i.isLt
      have hj' := j.isLt
      change L - 1 - i.val = L - 1 - j.val at hij
      exact Fin.ext (by omega)
  · refine (Finset.card_le_card_of_injOn (fun i : Fin L => i.val)
      (t := Finset.range s.natAbs) ?_ ?_).trans_eq (Finset.card_range _)
    · intro i hi
      change i ∈ outside L s at hi
      have h := (Finset.mem_filter.mp hi).2
      have hi' := i.isLt
      unfold inWord at h
      apply Finset.mem_range.mpr
      change i.val < s.natAbs
      omega
    · exact fun _ _ _ _ h => Fin.ext h

private theorem shifted_mem_row {L : ℕ} (q : Nat.Primes) [NeZero q.val]
    (z : ProfiniteInt) (i : Fin L) (h : ℤ)
    (hi : i ∈ rowIndices L q.val z)
    (hs : inWord L ((i.val : ℤ) + (q.val : ℤ) * h)) :
    (⟨((i.val : ℤ) + (q.val : ℤ) * h).toNat, toNat_lt_of_inWord hs⟩ : Fin L) ∈
      rowIndices L q.val z := by
  have hz : (((i.val : ℤ) + (q.val : ℤ) * h).toNat : ℤ) =
      (i.val : ℤ) + (q.val : ℤ) * h := Int.toNat_of_nonneg hs.1
  simp only [rowIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    ProfiniteInt.Divides, map_add, map_natCast] at hi ⊢
  rw [← Int.cast_natCast, hz]
  have hq : (q.val : ZMod q.val) = 0 := ZMod.natCast_self _
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hq, zero_mul, add_zero] using hi

private theorem shifted_sum_le {L : ℕ} (q : Nat.Primes) [NeZero q.val]
    (z : ProfiniteInt) (h : ℤ) (f : Fin L → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ rowIndices L q.val z,
      (if hs : inWord L ((i.val : ℤ) + (q.val : ℤ) * h) then
        f ⟨((i.val : ℤ) + (q.val : ℤ) * h).toNat, toNat_lt_of_inWord hs⟩ else 0) ≤
      ∑ i ∈ rowIndices L q.val z, f i := by
  classical
  let s := (q.val : ℤ) * h
  let R := rowIndices L q.val z
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin L => inWord L ((i.val : ℤ) + s))
    (by intro i _ hi; by_contra hn; exact hi (dite_eq_right hn))]
  let e (i : Fin L) : Fin L :=
    if hi : inWord L ((i.val : ℤ) + s) then
      ⟨((i.val : ℤ) + s).toNat, toNat_lt_of_inWord hi⟩ else i
  apply Finset.sum_le_sum_of_injOn e
  · intro i hi j hj hij
    change i ∈ R.filter _ at hi
    change j ∈ R.filter _ at hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have he := congrArg Fin.val hij
    simp only [e, dite_eq_left hi', dite_eq_left hj'] at he
    have := hi'.1
    have := hj'.1
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi' := Finset.mem_filter.mp hi
    rw [show e i = _ from dite_eq_left hi'.2]
    exact shifted_mem_row q z i h hi'.1 hi'.2
  · intro i hi
    have hi' : inWord L ((i.val : ℤ) + s) := (Finset.mem_filter.mp hi).2
    have hi'' : inWord L ((i.val : ℤ) + (q.val : ℤ) * h) := hi'
    simp only [e, dite_eq_left hi', dite_eq_left hi'']
    exact le_rfl
  · exact fun i _ _ => hf i

private theorem zeroExtend_bounded {L : ℕ} {F : Fin L → ℂ}
    (h : ∀ i, ‖F i‖ ≤ 1) (s : ℤ) : ‖zeroExtendWord F s‖ ≤ 1 := by
  unfold zeroExtendWord
  split_ifs with hs ht
  · exact h _
  all_goals simp

private theorem norm_predictedArray (D : VectorPrediction A d.period B P J ν) (m x q i) :
    ‖predictedArray d D m x q i‖ ≤ 1 := by
  rw [predictedArray, norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_weight A d q i.val x.1)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun j _ => zeroExtend_bounded (D.decode_bounded m x j) _)

private def predictionArrays (D : VectorPrediction A d.period B P J ν) :
    AffinePhaseAverageSpec.Arrays D.context J where
  value := predictedArray d D
  measurable_value m q i := by
    apply (AffineRecover.background_measurable d D.context q i).mul
    apply Finset.measurable_prod
    intro j _
    unfold zeroExtendWord
    split_ifs
    · exact D.decode_measurable m j _
    all_goals exact measurable_const

private theorem probability (C : PredictionContext A d.period B P ν) :
    IsProbabilityMeasure (law A P ν) := by
  letI := C.auxiliary_probability
  letI := A.prefixModel.probability (cutoff P)
  unfold law
  infer_instance

private theorem integrable_prediction (D : VectorPrediction A d.period B P J ν)
    (q : Nat.Primes) (i : Fin (P * J).val) :
    Integrable (fun x => predictedArray d D (D.context.message x) x q i) (law A P ν) := by
  letI := probability (d := d) D.context
  apply (integrable_const (1 : ℝ)).mono' _ (ae_of_all _ fun x => norm_predictedArray D _ x q i)
  let T := NullMeasurableSpace (Sample k Aux) (law A P ν)
  have hm : Measurable (fun x : T => D.context.message x) := D.context.message_measurable
  have hf : Measurable (fun p : T × Fin D.context.messageCount.val =>
      predictedArray d D p.2 p.1 q i) :=
    measurable_from_prod_countable_left fun m =>
      ((predictionArrays D).measurable_value m q i).mono D.context.background_le le_rfl
  exact (show NullMeasurable _ (law A P ν) from
    hf.comp (measurable_id.prodMk hm)).aemeasurable.aestronglyMeasurable

private theorem projected_bound (D : VectorPrediction A d.period B P J ν) :
    ∀ᵐ x ∂law A P ν, ∀ j : Fin k, ∀ l : ℤ, ‖shiftedProjectedReading A j l x.1‖ ≤ 1 := by
  have hh (j : Fin k) (l : ℤ) :
      ∀ᵐ y ∂reference A, ‖shiftedProjectedReading A j l y‖ ≤ 1 :=
    (AffineReference.shift_nonsingular A l).quasiMeasurePreserving.ae
      (p := fun x => ‖projectedReading A j x‖ ≤ 1)
      (AffineReference.projectedReading_properties A j).2.1
  refine (AffinePrediction.law_fst D.context).quasiMeasurePreserving.ae
    (p := fun y => ∀ (j : Fin k) (l : ℤ), ‖shiftedProjectedReading A j l y‖ ≤ 1)
    ((prefix_ac A (cutoff P)).ae_le ?_)
  exact ae_all_iff.mpr (fun j => ae_all_iff.mpr (hh j))

private theorem integrable_discrepancy (D : VectorPrediction A d.period B P J ν)
    (i : Fin (P * J).val) : Integrable (fun x => discrepancy D x i) (law A P ν) := by
  letI := probability (d := d) D.context
  unfold discrepancy
  apply integrable_finsetSum
  intro j _
  apply (Integrable.norm (μ := law A P ν))
  apply Integrable.sub
  · exact (integrable_const (1 : ℝ)).mono'
      (show NullMeasurable _ (law A P ν) from
        AffinePrediction.word_measurable D j i).aemeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => AffinePrediction.wordBounded D x j i)
  · exact (integrable_const (1 : ℝ)).mono'
      (((projected_aestronglyMeasurable A j i.val).mono_ac
        (prefix_ac A (cutoff P))).comp_measurePreserving (AffinePrediction.law_fst D.context))
      ((projected_bound D).mono fun x hx => hx j i.val)

private def rowSet (q : Nat.Primes) (i : ℕ) : Set (Sample k Aux) :=
  Prod.fst ⁻¹' rowEvent A q i

private theorem rowSet_measurable (q : Nat.Primes) (i : ℕ) :
    MeasurableSet (rowSet (A := A) (Aux := Aux) q i) :=
  measurable_fst (measurable_rowEvent A q i)

omit [MeasurableSpace Aux] in
private theorem row_eq_sum {K : Type*} [Field K] (q : Nat.Primes)
    (f : Sample k Aux → Fin (P * J).val → K) (x : Sample k Aux) :
    rowMean K P J q (A.prefixModel.z x.1) (f x) =
      ((q.val : K) / ((P * J).val : K)) *
        ∑ i : Fin (P * J).val, (rowSet (A := A) q i.val).indicator (fun x => f x i) x := by
  classical
  unfold rowMean rowAverage rowIndices
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he := mem_rowEvent A q i.val x.1
  by_cases h : x.1 ∈ rowEvent A q i.val
  · rw [ite_eq_left (he.mp h), indicator_of_mem (show x ∈ rowSet (A := A) q i.val from h)]
  · rw [ite_eq_right (mt he.mpr h), indicator_of_notMem (show x ∉ rowSet (A := A) q i.val from h)]

private theorem integrable_row {K : Type*} [RCLike K] (q : Nat.Primes)
    (f : Sample k Aux → Fin (P * J).val → K)
    (hf : ∀ i, Integrable (fun x => f x i) (law A P ν)) :
    Integrable (fun x => rowMean K P J q (A.prefixModel.z x.1) (f x)) (law A P ν) := by
  simp_rw [row_eq_sum (A := A) q f]
  exact (integrable_finsetSum _ fun i _ => (hf i).indicator (rowSet_measurable q i.val)).const_mul _

private theorem rowSet_mass (C : PredictionContext A d.period B P ν) (q : Nat.Primes) (i : ℕ) :
    law A P ν (rowSet (A := A) q i) = (q.val : ℝ≥0∞)⁻¹ := by
  have hf := AffinePrediction.law_fst C
  unfold rowSet
  rw [← Measure.map_apply measurable_fst (measurable_rowEvent A q i), hf.map_eq]
  unfold rowEvent
  rw [← Measure.map_apply (prefix_shift A (cutoff P) (i : ℤ)).measurable
    (OrdinaryV89.CodingModel.measurable_phase A.prefixModel.toPrefixData _),
    (prefix_shift A (cutoff P) (i : ℤ)).map_eq, phase_mass]
  rfl


private theorem integrable_prime {K : Type*} [RCLike K] (V : Finset Nat.Primes)
    (f : Nat.Primes → Sample k Aux → K)
    (hf : ∀ q ∈ V, Integrable (f q) (law A P ν)) :
    Integrable (fun x => primeMean K V (fun q => f q x)) (law A P ν) :=
  (integrable_finsetSum V hf).const_mul _

private theorem prime_integral {K : Type*} [RCLike K] (V : Finset Nat.Primes)
    (f : Nat.Primes → Sample k Aux → K)
    (hf : ∀ q ∈ V, Integrable (f q) (law A P ν)) :
    (∫ x, primeMean K V (fun q => f q x) ∂law A P ν) =
      primeMean K V (fun q => ∫ x, f q x ∂law A P ν) := by
  unfold primeMean
  rw [integral_const_mul, integral_finsetSum _ hf]

private theorem prime_nonneg {V : Finset Nat.Primes} {f : Nat.Primes → ℝ}
    (hf : ∀ q ∈ V, 0 ≤ f q) : 0 ≤ primeMean ℝ V f := by
  unfold primeMean
  positivity [Finset.sum_nonneg hf]

private theorem prime_mono {V : Finset Nat.Primes} {f g : Nat.Primes → ℝ}
    (h : ∀ q ∈ V, f q ≤ g q) : primeMean ℝ V f ≤ primeMean ℝ V g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

private theorem prime_const (V : Finset Nat.Primes) (hV : V.Nonempty) (a : ℝ) :
    primeMean ℝ V (fun _ => a) = a := by
  unfold primeMean
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (V.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV.card_ne_zero
  field_simp

private theorem prime_norm_sub_le (V : Finset Nat.Primes) (f g : Nat.Primes → ℂ) :
    ‖primeMean ℂ V f - primeMean ℂ V g‖ ≤ primeMean ℝ V (fun q => ‖f q - g q‖) := by
  unfold primeMean
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private theorem row_norm_sub_le (q : Nat.Primes) (z : ProfiniteInt)
    (f g : Fin (P * J).val → ℂ) :
    ‖rowMean ℂ P J q z f - rowMean ℂ P J q z g‖ ≤
      rowMean ℝ P J q z (fun i => ‖f i - g i‖) := by
  unfold rowMean rowAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

private def boundary (q : Nat.Primes) (z : ProfiniteInt) (s : ℤ) : ℝ :=
  rowMean ℝ P J q z (fun i => if i ∈ outside (P * J).val s then 1 else 0)

private theorem boundary_integrable (C : PredictionContext A d.period B P ν)
    (q : Nat.Primes) (s : ℤ) :
    Integrable (fun x => boundary (P := P) (J := J) q (A.prefixModel.z x.1) s) (law A P ν) := by
  letI := probability (d := d) C
  exact integrable_row q _ (fun _ => integrable_const _)

private theorem boundary_integral (C : PredictionContext A d.period B P ν) (q : Nat.Primes)
    (s : ℤ) :
    (∫ x, boundary (P := P) (J := J) q (A.prefixModel.z x.1) s ∂law A P ν) =
      ((outside (P * J).val s).card : ℝ) / ((P * J).val : ℝ) := by
  classical
  letI := probability (d := d) C
  unfold boundary
  simp_rw [row_eq_sum (A := A) q (fun _ i => (if i ∈ outside (P * J).val s then 1 else 0 : ℝ))]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    (integrable_const _).indicator (rowSet_measurable (A := A) (Aux := Aux) q i.val))]
  have hi (i : Fin (P * J).val) :
      (∫ x, (rowSet (A := A) q i.val).indicator
          (fun _ => (if i ∈ outside (P * J).val s then 1 else 0 : ℝ)) x ∂law A P ν) =
        if i ∈ outside (P * J).val s then (q.val : ℝ)⁻¹ else 0 := by
    split_ifs with h
    · rw [integral_indicator_const _ (rowSet_measurable q i.val), measureReal_def, rowSet_mass C,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, mul_one]
    · simp
  simp_rw [hi, ← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hq : (q.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  have hL : ((P * J).val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P * J).property.ne'
  field_simp

private theorem row_replacement (D : VectorPrediction A d.period B P J ν)
    (q : Nat.Primes) (x : Sample k Aux)
    (hx : ∀ j : Fin k, ∀ l : ℤ, ‖shiftedProjectedReading A j l x.1‖ ≤ 1) :
    ‖rowMean ℂ P J q (A.prefixModel.z x.1) (predictedArray d D (D.context.message x) x q) -
        rowMean ℂ P J q (A.prefixModel.z x.1) (fun i => factor A d q i.val x.1)‖ ≤
      rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy D x) +
        ∑ j, boundary (P := P) (J := J) q (A.prefixModel.z x.1) ((q.val : ℤ) * d.shifts j) := by
  let z := A.prefixModel.z x.1
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  let L := (P * J).val
  let R := rowIndices L q.val z
  let s (j : Fin k) := (q.val : ℤ) * d.shifts j
  let f (j : Fin k) (i : Fin L) :=
    ‖word D x j i - shiftedProjectedReading A j i.val x.1‖
  let e (j : Fin k) (i : Fin L) :=
    if hi : inWord L ((i.val : ℤ) + s j) then
      f j ⟨((i.val : ℤ) + s j).toNat, toNat_lt_of_inWord hi⟩ else 0
  let b (j : Fin k) (i : Fin L) := if i ∈ outside L (s j) then (1 : ℝ) else 0
  have hsite (i : Fin L) :
      ‖predictedArray d D (D.context.message x) x q i - factor A d q i.val x.1‖ ≤
        ∑ j, (e j i + b j i) := by
    unfold predictedArray factor
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_weight A d q i.val x.1)).trans ?_
    refine (norm_prod_sub_le _ _ _ (fun j => zeroExtend_bounded (D.decode_bounded _ _ j) _)
      (fun j => hx j _)).trans (Finset.sum_le_sum fun j _ => ?_)
    change ‖zeroExtendWord (word D x j) ((i.val : ℤ) + s j) -
      shiftedProjectedReading A j ((i.val : ℤ) + s j) x.1‖ ≤ _
    by_cases hi : inWord L ((i.val : ℤ) + s j)
    · have hn : i ∉ outside L (s j) := by simp [outside, hi]
      have he := Int.toNat_of_nonneg hi.1
      have hl : ((i.val : ℤ) + s j).toNat < (P * J).val := toNat_lt_of_inWord hi
      simp only [e, dite_eq_left hi, b, ite_eq_right hn, add_zero, zeroExtendWord, ite_eq_left hi.1,
        dite_eq_left hl, f, he, le_refl]
    · have hn : i ∈ outside L (s j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hz : zeroExtendWord (word D x j) ((i.val : ℤ) + s j) = 0 := by
        unfold zeroExtendWord
        split_ifs with h₀ hL
        · exact False.elim (hi ⟨h₀, by omega⟩)
        all_goals rfl
      simpa only [e, dite_eq_right hi, b, ite_eq_left hn, hz, zero_sub, norm_neg, zero_add] using
        hx j ((i.val : ℤ) + s j)
  refine (row_norm_sub_le q z _ _).trans ?_
  unfold rowMean rowAverage
  change ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, _) ≤
    ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, ∑ j, f j i) +
      ∑ j, ((q.val : ℝ) / (L : ℝ)) * (∑ i ∈ R, b j i)
  rw [← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum fun i _ => hsite i).trans ?_
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := R) (f := fun i j => e j i),
    Finset.sum_comm (s := R) (f := fun i j => b j i),
    Finset.sum_comm (s := R) (f := fun i j => f j i)]
  exact add_le_add (Finset.sum_le_sum fun j _ =>
    shifted_sum_le q z (d.shifts j) (f j) (fun _ => norm_nonneg _)) le_rfl


private def originalRow (q : Nat.Primes) (x : Sample k Aux) : ℂ :=
  rowMean ℂ P J q (A.prefixModel.z x.1) (fun i => factor A d q i.val x.1)

private def predictedRow (D : VectorPrediction A d.period B P J ν)
    (q : Nat.Primes) (x : Sample k Aux) : ℂ :=
  rowMean ℂ P J q (A.prefixModel.z x.1) (predictedArray d D (D.context.message x) x q)

private def predictedFull (D : VectorPrediction A d.period B P J ν)
    (q : Nat.Primes) (x : Sample k Aux) : ℂ :=
  intervalMean ℂ P J (predictedArray d D (D.context.message x) x q)

private theorem originalRow_integrable (C : PredictionContext A d.period B P ν) (q : Nat.Primes) :
    Integrable (originalRow (A := A) (d := d) (P := P) (J := J) q) (law A P ν) := by
  letI := probability (d := d) C
  apply integrable_row
  intro i
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((factor_measurable A d q i.val).mono_ac (prefix_ac A (cutoff P))).comp_measurePreserving
      (AffinePrediction.law_fst C)
  · exact (AffinePrediction.law_fst C).quasiMeasurePreserving.ae
      ((prefix_ac A (cutoff P)).ae_le (factor_bound A d q i.val))

private theorem predictedRow_integrable (D : VectorPrediction A d.period B P J ν)
    (q : Nat.Primes) : Integrable (predictedRow D q) (law A P ν) :=
  integrable_row q _ (integrable_prediction D q)

private theorem predictedFull_integrable (D : VectorPrediction A d.period B P J ν)
    (q : Nat.Primes) : Integrable (predictedFull D q) (law A P ν) :=
  (integrable_finsetSum Finset.univ fun i _ => integrable_prediction D q i).const_mul _

private theorem fullCorrelation_bounded (D : VectorPrediction A d.period B P J ν) :
    ‖fullCorrelation d D‖ ≤ 1 := by
  letI := probability (d := d) D.context
  have h (q : Nat.Primes) (x : Sample k Aux) : ‖predictedFull D q x‖ ≤ 1 := by
    unfold predictedFull intervalMean intervalAverage
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    calc
      _ ≤ (1 / ((P * J).val : ℝ)) * ∑ i, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => norm_predictedArray D _ x q i)) (by positivity)
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (P * J).property.ne')
  unfold fullCorrelation
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans_eq (by simp)
  change ‖primeMean ℂ (largePrimes P) (fun q => predictedFull D q x)‖ ≤ 1
  unfold primeMean
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun q _ => h q x)) (by positivity)).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hcard : (largePrimes P).card = 0
  · simp [hcard]
  · rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr hcard)]

private def largeError (D : VectorPrediction A d.period B P J ν) : ℝ :=
  ∫ x, primeMean ℝ (largePrimes P) (fun q =>
    rowMean ℝ P J q (A.prefixModel.z x.1) (discrepancy D x)) ∂law A P ν

private theorem largeError_nonneg (D : VectorPrediction A d.period B P J ν) :
    0 ≤ largeError D := by
  apply integral_nonneg
  intro x
  apply prime_nonneg
  intro q _
  unfold rowMean rowAverage discrepancy
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem largeError_le (D : VectorPrediction A d.period B P J ν) :
    largeError D ≤ combinedError D := by
  apply le_add_of_nonneg_right
  apply integral_nonneg
  intro x
  apply prime_nonneg
  intro q _
  unfold rowMean rowAverage discrepancy
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

private def boundaryCost (d : CorrelationData k) (J : ℕ+) : ℝ :=
  (2 * ∑ j, ((d.shifts j).natAbs : ℝ)) / (J.val : ℝ)

private theorem boundary_prime_le (C : PredictionContext A d.period B P ν)
    (q : Nat.Primes) (hq : q ∈ largePrimes P) :
    (∫ x, ∑ j, boundary (P := P) (J := J) q (A.prefixModel.z x.1)
      ((q.val : ℤ) * d.shifts j) ∂law A P ν) ≤ boundaryCost d J := by
  rw [integral_finsetSum _ (fun j _ => boundary_integrable C q ((q.val : ℤ) * d.shifts j))]
  simp_rw [boundary_integral C q]
  have hq' : (q.val : ℝ) ≤ 2 * (P.val : ℝ) := by
    exact_mod_cast ((AffinePrediction.memLargePrimes P q).mp hq).2
  calc
    _ ≤ ∑ j, (2 * (P.val : ℝ) * ((d.shifts j).natAbs : ℝ)) / ((P * J).val : ℝ) := by
      refine Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right ?_ (by positivity)
      have hc := outside_card (P * J).val ((q.val : ℤ) * d.shifts j)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hc
      exact (by exact_mod_cast hc : _ ≤ (q.val : ℝ) * ((d.shifts j).natAbs : ℝ)).trans
        (mul_le_mul_of_nonneg_right hq' (by positivity))
    _ = boundaryCost d J := by
      unfold boundaryCost
      simp only [PNat.mul_coe, Nat.cast_mul, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hp : (P.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.property.ne'
      have hj : (J.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr J.property.ne'
      field_simp

private theorem replacement_integral (D : VectorPrediction A d.period B P J ν)
    (hV : (largePrimes P).Nonempty) :
    ‖(∫ x, primeMean ℂ (largePrimes P) (fun q => predictedRow D q x) ∂law A P ν) -
      (∫ x, primeMean ℂ (largePrimes P)
        (fun q => originalRow (A := A) (P := P) (J := J) (d := d) q x) ∂law A P ν)‖ ≤
      largeError D + boundaryCost d J := by
  let V := largePrimes P
  let z (x : Sample k Aux) := A.prefixModel.z x.1
  let E (q : Nat.Primes) (x : Sample k Aux) := rowMean ℝ P J q (z x) (discrepancy D x)
  let H (q : Nat.Primes) (x : Sample k Aux) :=
    ∑ j, boundary (P := P) (J := J) q (z x) ((q.val : ℤ) * d.shifts j)
  have hE (q : Nat.Primes) : Integrable (E q) (law A P ν) :=
    integrable_row q _ (integrable_discrepancy D)
  have hH (q : Nat.Primes) : Integrable (H q) (law A P ν) :=
    integrable_finsetSum _ fun j _ => boundary_integrable D.context q _
  have hH' : (∫ x, primeMean ℝ V (fun q => H q x) ∂law A P ν) ≤ boundaryCost d J := by
    rw [prime_integral _ H (fun q _ => hH q), ← prime_const V hV (boundaryCost d J)]
    exact prime_mono (fun q hq => boundary_prime_le D.context q hq)
  rw [← integral_sub (integrable_prime V _ (fun q _ => predictedRow_integrable D q))
    (integrable_prime V _ (fun q _ => originalRow_integrable D.context (J := J) q))]
  refine (norm_integral_le_of_norm_le
    ((integrable_prime V E (fun q _ => hE q)).add (integrable_prime V H (fun q _ => hH q)))
    ?_).trans ?_
  · filter_upwards [projected_bound D] with x hx
    calc
      _ ≤ primeMean ℝ V (fun q => ‖predictedRow D q x - originalRow (A := A) (d := d) (P := P) (J := J) q x‖) :=
        prime_norm_sub_le _ _ _
      _ ≤ primeMean ℝ V (fun q => E q x + H q x) :=
        prime_mono (fun q _ => row_replacement D q x hx)
      _ = _ := by unfold primeMean; rw [Finset.sum_add_distrib, mul_add]; rfl
  · change (∫ x, primeMean ℝ V (fun q => E q x) +
        primeMean ℝ V (fun q => H q x) ∂law A P ν) ≤ _
    rw [integral_add (integrable_prime V E (fun q _ => hE q)) (integrable_prime V H (fun q _ => hH q))]
    exact add_le_add_right hH' _

private theorem phase_integral (D : VectorPrediction A d.period B P J ν) :
    ‖(∫ x, primeMean ℂ (largePrimes P) (fun q => predictedRow D q x) ∂law A P ν) -
      fullCorrelation d D‖ ≤ AffinePhaseAverageSpec.error D.context (predictionArrays D) true := by
  unfold fullCorrelation
  change ‖(∫ x, primeMean ℂ (largePrimes P) (fun q => predictedRow D q x) ∂law A P ν) -
    (∫ x, primeMean ℂ (largePrimes P) (fun q => predictedFull D q x) ∂law A P ν)‖ ≤ _
  rw [← integral_sub (integrable_prime _ _ (fun q _ => predictedRow_integrable D q))
    (integrable_prime _ _ (fun q _ => predictedFull_integrable D q))]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  unfold AffinePhaseAverageSpec.error
  congr 1
  funext x
  unfold AffinePhaseAverageSpec.primeFamily primeMean
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  rfl

private theorem original_lower (C : PredictionContext A d.period B P ν)
    (hP : d.period.val ≤ P.val) (hV : (largePrimes P).Nonempty) (γ : ℂ)
    (hγ : correlation A d = γ) :
    ‖γ‖ / 2 ≤ ‖∫ x, primeMean ℂ (largePrimes P)
      (fun q => originalRow (A := A) (d := d) (P := P) (J := J) q x) ∂law A P ν‖ := by
  letI := C.auxiliary_probability
  let V := largePrimes P
  rw [prime_integral V _ (fun q _ => originalRow_integrable C (J := J) q)]
  have hrec : ∀ q ∈ V, (∫ x, originalRow (A := A) (d := d) (P := P) (J := J) q x ∂law A P ν) =
      (((q.val : ℝ) / (2 * (P.val : ℝ))) : ℂ) * γ := by
    intro q hq
    have hlt := hP.trans_lt ((AffinePrediction.memLargePrimes P q).mp hq).1
    unfold originalRow factor
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using AffineRecover.recover_correlation A d P J ν q hq
        (Nat.coprime_of_lt_prime d.period.property.ne' hlt q.property) γ hγ
  let c (q : Nat.Primes) : ℝ := (q.val : ℝ) / (2 * (P.val : ℝ))
  have he : primeMean ℂ V (fun q => ∫ x, originalRow (A := A) (d := d) (P := P) (J := J) q x ∂law A P ν) =
      (primeMean ℝ V c : ℂ) * γ := by
    unfold primeMean
    rw [Finset.sum_congr rfl hrec, ← Finset.sum_mul, ← mul_assoc]
    dsimp only [c]
    push_cast
    rfl
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (prime_nonneg fun q _ => by dsimp [c]; positivity), div_eq_mul_inv, mul_comm ‖γ‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← prime_const V hV (2 : ℝ)⁻¹]
  apply prime_mono
  intro q hq
  have hq' : (P.val : ℝ) ≤ q.val := by
    exact_mod_cast ((AffinePrediction.memLargePrimes P q).mp hq).1.le
  dsimp only [c]
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem prime_nonempty (P : ℕ+) : (largePrimes P).Nonempty := by
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.bertrand P.val P.property.ne'
  exact ⟨⟨q, hq⟩, (AffinePrediction.memLargePrimes P _).2 ⟨hlo, hhi⟩⟩

theorem lowerCorrelation : lowerCorrelationStatement := by
  intro k v A d B hB Aux _ P J ν D M γ hγ hP hJ hM hRate hErr
  have hphase := AffinePhaseAverage.phaseAverage A d.period B hB Aux P J ν
    (fun n => (D n).context) (fun n => predictionArrays (D n)) M hP hJ hM hRate
    ⟨1, fun n => ae_of_all _ fun x q i => norm_predictedArray (D n) _ x q i⟩ true
  have hlarge : Tendsto (fun n => largeError (D n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => largeError_nonneg (D n)) (fun n => largeError_le (D n)) hErr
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
  let μ := law A (P n) (ν n)
  let V := largePrimes (P n)
  let F := fullCorrelation d (D n)
  let R := ∫ x, primeMean ℂ V (fun q => predictedRow (D n) q x) ∂μ
  let Z := ∫ x, primeMean ℂ V (fun q => originalRow (A := A) (d := d) (P := P n) (J := J n) q x) ∂μ
  have hV := prime_nonempty (P n)
  have hZ : ‖γ‖ / 2 ≤ ‖Z‖ := original_lower (J := J n) (D n).context hp hV γ hγ
  have hZR : ‖R - Z‖ ≤ largeError (D n) + boundaryCost d (J n) :=
    replacement_integral (D n) hV
  have hRF : ‖R - F‖ ≤ _ := phase_integral (D n)
  have htri : ‖Z‖ ≤ ‖F‖ + ‖R - F‖ + ‖R - Z‖ := by
    calc
      ‖Z‖ ≤ ‖R‖ + ‖R - Z‖ := by
        have hh := norm_sub_norm_le Z R
        rw [norm_sub_rev Z R] at hh
        linarith
      _ ≤ _ := by
        have h := norm_sub_norm_le R F
        linarith
  change y ≤ ‖F‖
  linarith

end

end OrdinaryV89.AffineLargeCorrelation
