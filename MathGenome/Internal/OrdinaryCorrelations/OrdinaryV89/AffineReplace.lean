import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineReplace
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReference
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecords
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal

namespace OrdinaryV89.AffineReplace

open AffineFieldsSpec AffineModelSpec AffineRecords AffineReplaceSpec CodingModelSpec

noncomputable section

set_option maxHeartbeats 600000

variable {k : ℕ} {v : Factors k} {A : Model v}

private abbrev X (j : Fin k) (y : PositiveRecord k) := centralReading j y.val
private abbrev μ (A : Model v) := completedReference A

private theorem completed_le (A : Model v) :
    (inferInstance : MeasurableSpace (PositiveRecord k)) ≤ completedSpace A :=
  fun _ hs => hs.nullMeasurableSet

private theorem invariant_le (A : Model v) : dilationInvariant A ≤ completedSpace A :=
  AffineFields.dilationInvariantUnder_le_completedSpace A univ

private instance : IsProbabilityMeasure (μ A) :=
  ⟨(AffineReference.reference_probability A).measure_univ⟩

private theorem trim_completed (A : Model v) :
    (μ A).trim (completed_le A) = reference A := by
  ext s hs
  rw [trim_measurableSet_eq (completed_le A) hs]
  rfl

private theorem integral_completed {f : PositiveRecord k → ℂ}
    (hf : AEStronglyMeasurable f (reference A)) :
    (∫ y, f y ∂μ A) = ∫ y, f y ∂reference A := by
  have ht : AEStronglyMeasurable f ((μ A).trim (completed_le A)) := by
    rw [trim_completed]
    exact hf
  have he := integral_trim_ae (completed_le A) ht
  rwa [trim_completed] at he

private theorem integrable_completed {f : PositiveRecord k → ℂ}
    (hf : Integrable f (reference A)) : Integrable f (μ A) := by
  have hm := hf.aestronglyMeasurable.aemeasurable.nullMeasurable.measurable'
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have het : AEMeasurable (fun y => ‖f y‖ₑ) ((μ A).trim (completed_le A)) := by
    rw [trim_completed]
    exact hf.aestronglyMeasurable.aemeasurable.enorm
  have h := lintegral_trim_ae (completed_le A) het
  rw [trim_completed] at h
  change (∫⁻ y, ‖f y‖ₑ ∂μ A) < ∞
  rw [← h]
  exact hf.hasFiniteIntegral

private theorem integrable_test {F : PositiveRecord k → ℂ} (hF : IsTest A F) :
    Integrable F (reference A) := by
  obtain ⟨r, h, W, φ, _, hW, hφ, ⟨C, hC⟩, hF⟩ := hF
  let _ : IsProbabilityMeasure (reference A) := AffineReference.reference_probability A
  have hm : Measurable (testCoordinates A) :=
    A.prefixModel.measurable_u.prodMk
      (A.prefixModel.measurable_z.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)).fst)
  choose D hD using fun i => (hW i).2
  have hS (i : Fin r) :=
    (AffineReference.shift_nonsingular A (h i)).quasiMeasurePreserving
  have hM (i : Fin r) : AEMeasurable (fun y => W i (shiftAt A (h i) y)) (reference A) :=
    (show NullMeasurable (W i) (reference A) from
      (hW i).1.mono (invariant_le A) le_rfl).aemeasurable.comp_quasiMeasurePreserving (hS i)
  refine Integrable.of_bound
    (((hφ.comp hm).aemeasurable.mul
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hM i)).congr hF.symm).aestronglyMeasurable
    (C * ∏ i, max (D i) 0) ?_
  filter_upwards [hF, ae_all_iff.mpr fun i => (hS i).ae (hD i)] with y hy hb
  rw [hy, norm_mul]
  have hp : ‖∏ i, W i (shiftAt A (h i) y)‖ ≤ ∏ i, max (D i) 0 := by
    rw [Complex.norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun i _ => (hb i).trans (le_max_left _ _)
  exact mul_le_mul (hC _) hp (norm_nonneg _) ((norm_nonneg _).trans (hC (testCoordinates A y)))


private def realWeight (t : Cutoff) (x : ℝ × ProfiniteInt × Phases k) : ℝ :=
  (Iic t.val).indicator (fun u : ℝ => Real.exp u / t.val) x.1

private theorem measurable_realWeight (t : Cutoff) :
    Measurable (realWeight (k := k) t) :=
  ((Real.continuous_exp.measurable.div_const _).indicator measurableSet_Iic).comp measurable_fst

private theorem realWeight_bound (t : Cutoff) (x : ℝ × ProfiniteInt × Phases k) :
    ‖realWeight t x‖ ≤ Real.exp t.val / t.val := by
  unfold realWeight
  by_cases hx : x.1 ∈ Iic t.val
  · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le t.property.le)]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mem_Iic.mp hx)) t.property.le
  · rw [indicator_of_notMem hx, norm_zero]
    exact div_nonneg (Real.exp_pos _).le t.property.le

private theorem realWeight_eq (t : Cutoff) (y : PositiveRecord k) :
    (AffineReferenceSpec.prefixWeight A t y).toReal = realWeight t (testCoordinates A y) := by
  have hiff : y ∈ A.prefixModel.cutoffEvent t ↔
      (testCoordinates A y).1 ∈ Iic t.val := Iff.rfl
  by_cases h : y ∈ A.prefixModel.cutoffEvent t
  · rw [AffineReferenceSpec.prefixWeight, realWeight, indicator_of_mem h,
      indicator_of_mem (hiff.mp h), ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le t.property.le)]
    rfl
  · rw [AffineReferenceSpec.prefixWeight, realWeight, indicator_of_notMem h,
      indicator_of_notMem (fun he => h (hiff.mpr he)), ENNReal.toReal_zero]

private theorem weighted_test (t : Cutoff) {F : PositiveRecord k → ℂ} (hF : IsTest A F) :
    IsTest A (fun y => (realWeight t (testCoordinates A y) : ℂ) * F y) := by
  obtain ⟨r, h, W, φ, hh, hW, hφ, ⟨C, hC⟩, hF⟩ := hF
  refine ⟨r, h, W, fun x => (realWeight t x : ℂ) * φ x, hh, hW,
    (Complex.continuous_ofReal.measurable.comp (measurable_realWeight t)).mul hφ,
    ⟨(Real.exp t.val / t.val) * C, ?_⟩, ?_⟩
  · intro x
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (realWeight_bound t x) (hC x) (norm_nonneg _) (div_nonneg (Real.exp_pos _).le t.property.le)
  · filter_upwards [hF] with y hy
    rw [hy, mul_assoc]

private theorem conjugate_test {F : PositiveRecord k → ℂ} (hF : IsTest A F) :
    IsTest A (fun y => conj (F y)) := by
  obtain ⟨r, h, W, φ, hh, hW, hφ, ⟨C, hC⟩, hF⟩ := hF
  refine ⟨r, h, fun i y => conj (W i y), fun x => conj (φ x), hh, ?_,
    Complex.continuous_conj.measurable.comp hφ, ⟨C, by simpa only [Complex.norm_conj]⟩, ?_⟩
  · intro i
    obtain ⟨hm, D, hD⟩ := hW i
    exact ⟨Complex.continuous_conj.measurable.comp hm, D, by simpa only [Complex.norm_conj]⟩
  · filter_upwards [hF] with y hy
    rw [hy, map_mul, map_prod]

theorem replacement : replacementStatement := by
  intro k v A t j F hF
  let R : PositiveRecord k → ℂ := fun y => X j y - projectedReading A j y
  let G : PositiveRecord k → ℂ := fun y => (realWeight t (testCoordinates A y) : ℂ) * F y
  have hG := weighted_test t hF
  have hGi : Integrable G (μ A) :=
    integrable_completed (integrable_test hG)
  have hD := invariant_le A
  have hT := AffineFields.testField_le_completedSpace A
  have hX := AffineReference.centralReading_invariant A j
  have hZ := AffineReference.projectedReading_properties A j
  have hRm : Measurable[dilationInvariant A] R :=
    hX.1.sub (hZ.1.mono (AffineReference.testField_le_dilationInvariant A) le_rfl)
  have hRb : ∀ᵐ y ∂μ A, ‖R y‖ ≤ 2 := by
    filter_upwards [hX.2, hZ.2.1] with y hx hz
    have := norm_sub_le (X j y) (projectedReading A j y)
    change ‖X j y - projectedReading A j y‖ ≤ 2
    change ‖X j y‖ = 1 at hx
    linarith
  have hRi : Integrable R (μ A) :=
    Integrable.of_bound (hRm.mono hD le_rfl).aestronglyMeasurable 2 hRb
  have hXi : Integrable (X j) (μ A) :=
    Integrable.of_bound (hX.1.mono hD le_rfl).aestronglyMeasurable 1 (hX.2.mono fun _ h => h.le)
  have hZi : Integrable (projectedReading A j) (μ A) :=
    Integrable.of_bound (hZ.1.mono hT le_rfl).aestronglyMeasurable 1 hZ.2.1
  have hzero : condExp (testField A) (μ A) R =ᵐ[μ A] (fun _ => 0) := by
    refine (condExp_sub hXi hZi _).trans ?_
    rw [condExp_of_stronglyMeasurable hT hZ.1.stronglyMeasurable hZi]
    exact ae_of_all _ fun y => sub_self _
  have hPG : Measurable[testField A] (project A G) := by
    intro B hB
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨G, hG, B, hB, rfl⟩)
  let mulCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  -- Pull the residual through the dilation projection, then condition it on the test field.
  have hpull := condExp_stronglyMeasurable_bilin_of_bound mulCLM hD
    hRm.stronglyMeasurable hGi 2 hRb
  have hpull' := condExp_bilin_of_stronglyMeasurable_right mulCLM
    hPG.stronglyMeasurable
    (mulCLM.integrable_of_bilin_of_bdd_left 2
      (hRm.mono hD le_rfl).aestronglyMeasurable hRb
      (integrable_condExp (m := dilationInvariant A) (μ := μ A) (f := G))) hRi
  have hd := AffineReference.prefix_density A t
  have htop : ∀ᵐ y ∂reference A, AffineReferenceSpec.prefixWeight A t y < ∞ :=
    ae_of_all _ fun y => (hd.2.1 y).trans_lt ENNReal.ofReal_lt_top
  calc
    A.prefixModel.toPrefixData.expectation t (fun y => R y * F y) =
        ∫ y, R y * G y ∂reference A := by
      unfold PrefixData.expectation
      rw [hd.2.2.1, integral_withDensity_eq_integral_toReal_smul hd.1 htop]
      congr 1
      funext y
      rw [realWeight_eq t y, Complex.real_smul]
      change _ = R y * (_ * F y)
      ring
    _ = ∫ y, R y * G y ∂μ A := by
      exact (integral_completed
        ((show NullMeasurable R (reference A) from hRm.mono hD le_rfl).aemeasurable.aestronglyMeasurable.mul
          (integrable_test hG).aestronglyMeasurable)).symm
    _ = ∫ y, R y * project A G y ∂μ A := by
      rw [← integral_condExp (m := dilationInvariant A) hD]
      exact integral_congr_ae hpull
    _ = 0 := by
      rw [← integral_condExp (m := testField A) hT]
      calc
        _ = ∫ y, (condExp (testField A) (μ A) R y) * project A G y ∂μ A :=
          integral_congr_ae hpull'
        _ = _ := by
          rw [← integral_zero (α := PositiveRecord k) (G := ℂ) (μ := μ A)]
          apply integral_congr_ae
          filter_upwards [hzero] with y hy
          rw [hy, zero_mul]

theorem conjugate_replacement : conjugateReplacementStatement := by
  intro k v A t j F hF
  have h := replacement A t j _ (conjugate_test hF)
  unfold PrefixData.expectation at h ⊢
  rw [← Complex.conj_conj (∫ y, conj (X j y - projectedReading A j y) * F y ∂A.prefixModel.M t)]
  rw [← integral_conj]
  simp only [map_mul, Complex.conj_conj, h, map_zero]

private theorem shiftAt_add (A : Model v) (i l : ℤ) (y : PositiveRecord k) :
    shiftAt A i (shiftAt A l y) = shiftAt A (i + l) y := by
  unfold shiftAt
  rw [zpow_add]
  rfl

private theorem shiftBy_add (i l : ℤ) (y : Record k) :
    shiftBy i (shiftBy l y) = shiftBy (l + i) y := by
  simp only [shiftBy, Int.cast_add, add_assoc, mul_add, Prod.mk.injEq, true_and]
  funext j a b
  rw [add_comm ((a : ℕ) * i : ℤ)]

private theorem shiftAt_zero (A : Model v) (y : PositiveRecord k) : shiftAt A 0 y = y := by
  simp [shiftAt]

private theorem shiftBy_zero (y : Record k) : shiftBy 0 y = y := by
  simp [shiftBy]

private theorem shiftAt_val (A : Model v) (i : ℤ) (y : PositiveRecord k) :
    (shiftAt A i y).val = shiftBy i y.val := by
  have h₁ (x : PositiveRecord k) : (shiftAt A 1 x).val = shiftBy 1 x.val := by
    unfold shiftAt
    rw [zpow_one]
    exact A.shift_eq x
  have hneg (x : PositiveRecord k) : (shiftAt A (-1) x).val = shiftBy (-1) x.val := by
    have he := h₁ (shiftAt A (-1) x)
    rw [shiftAt_add, show (1 : ℤ) + -1 = 0 by decide, shiftAt_zero] at he
    have he' := congrArg (shiftBy (-1)) he
    rw [shiftBy_add, show (1 : ℤ) + -1 = 0 by decide, shiftBy_zero] at he'
    exact he'.symm
  induction i using Int.induction_on with
  | zero => rw [shiftAt_zero, shiftBy_zero]
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, ← shiftAt_add, h₁, ih, shiftBy_add, add_comm (n : ℤ) 1]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), ← shiftAt_add, hneg, ih, shiftBy_add, add_comm (-(n : ℤ)) (-1)]

private theorem prefix_shift (A : Model v) (t : Cutoff) (i : ℤ) :
    MeasurePreserving (shiftAt A i) (A.prefixModel.M t) (A.prefixModel.M t) := by
  have h := A.prefixModel.shift_preserves t
  cases i with
  | ofNat n =>
    rw [show Int.ofNat n = (n : ℤ) from rfl]
    unfold shiftAt
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact h.iterate n
  | negSucc n =>
    unfold shiftAt
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact (h.symm A.prefixModel.S).iterate (n + 1)

private theorem prefix_integral_shift (A : Model v) (t : Cutoff) (i : ℤ)
    (f : PositiveRecord k → ℂ) :
    (∫ y, f (shiftAt A i y) ∂A.prefixModel.M t) = ∫ y, f y ∂A.prefixModel.M t := by
  let e : PositiveRecord k ≃ᵐ PositiveRecord k :=
    ⟨A.prefixModel.S.toEquiv ^ i, (prefix_shift A t i).measurable,
      by
        have hm := (prefix_shift A t (-i)).measurable
        unfold shiftAt at hm
        rw [zpow_neg] at hm
        exact hm⟩
  exact (prefix_shift A t i).integral_comp' (f := e) f

private theorem prefix_ac (A : Model v) (t : Cutoff) : A.prefixModel.M t ≪ reference A := by
  rw [(AffineReference.prefix_density A t).2.2.1]
  exact withDensity_absolutelyContinuous _ _

private theorem replace_products (A : Model v) (t : Cutoff) (h : Fin k → ℤ)
    (hh : Function.Injective h) (φ : ProfiniteInt × Phases k → ℂ)
    (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ y, φ (y.val.2.1, y.val.2.2.1) *
      ∏ j, projectedReading A j (shiftAt A (h j) y) ∂A.prefixModel.M t) =
    ∫ y, φ (y.val.2.1, y.val.2.2.1) * ∏ j, X j (shiftAt A (h j) y) ∂A.prefixModel.M t := by
  classical
  let W (s : Finset (Fin k)) (i : Fin k) : PositiveRecord k → ℂ :=
    if i ∈ s then projectedReading A i else X i
  have hW (s : Finset (Fin k)) (i : Fin k) :
      Measurable[dilationInvariant A] (W s i) ∧ ∀ᵐ y ∂reference A, ‖W s i y‖ ≤ 1 := by
    by_cases hi : i ∈ s
    · have hz := AffineReference.projectedReading_properties A i
      simpa only [W, ite_eq_left hi] using
        And.intro (hz.1.mono (AffineReference.testField_le_dilationInvariant A) le_rfl) hz.2.1
    · have hx := AffineReference.centralReading_invariant A i
      simpa only [W, ite_eq_right hi] using And.intro hx.1 (hx.2.mono fun _ e => e.le)
  let Q (s : Finset (Fin k)) (y : PositiveRecord k) :=
    φ (y.val.2.1, y.val.2.2.1) * ∏ i, W s i (shiftAt A (h i) y)
  have hQ (s : Finset (Fin k)) : Integrable (Q s) (A.prefixModel.M t) := by
    let _ := A.prefixModel.probability t
    have hm (i : Fin k) : AEMeasurable (fun y => W s i (shiftAt A (h i) y)) (reference A) :=
      ((show NullMeasurable (W s i) (reference A) from
        (hW s i).1.mono (invariant_le A) le_rfl).aemeasurable).comp_quasiMeasurePreserving
          (AffineReference.shift_nonsingular A (h i)).quasiMeasurePreserving
    have hw : Measurable (fun y : PositiveRecord k => φ (y.val.2.1, y.val.2.2.1)) :=
      hφ.comp ((measurable_snd.comp measurable_subtype_coe).fst.prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)).fst)
    refine Integrable.of_bound
      ((hw.aemeasurable.mul (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hm i)).mono_ac
        (prefix_ac A t)).aestronglyMeasurable C ?_
    have hb := ae_all_iff.mpr fun i =>
      (AffineReference.shift_nonsingular A (h i)).quasiMeasurePreserving.ae (hW s i).2
    filter_upwards [(prefix_ac A t).ae_le hb] with y hy
    have hp : ‖∏ i, W s i (shiftAt A (h i) y)‖ ≤ 1 :=
      by rw [Complex.norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hy i
    exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (by simpa using hC _))
  -- Translate the selected site to zero. The other signed shifts are nonzero by injectivity.
  have eq_insert (s : Finset (Fin k)) (j : Fin k) (hj : j ∉ s) :
      (∫ y, Q (insert j s) y ∂A.prefixModel.M t) = ∫ y, Q s y ∂A.prefixModel.M t := by
    let φ' (x : ℝ × ProfiniteInt × Phases k) := φ (x.2.1 + ((-h j : ℤ) : ProfiniteInt), x.2.2)
    let F (y : PositiveRecord k) := φ' (testCoordinates A y) *
      ∏ i : {i : Fin k // i ≠ j}, W s i (shiftAt A (h i - h j) y)
    let e : Fin (Fintype.card {i : Fin k // i ≠ j}) ≃ {i : Fin k // i ≠ j} :=
      (Fintype.equivFin _).symm
    have hF : IsTest A F := by
      refine ⟨_, fun n => h (e n) - h j, fun n => W s (e n), φ',
        fun n he => (e n).property (hh (sub_eq_zero.mp he)), ?_, ?_,
        ⟨C, fun x => hC _⟩, ae_of_all _ fun y => ?_⟩
      · intro n
        exact ⟨(hW s (e n)).1, 1, (hW s (e n)).2⟩
      · exact hφ.comp ((measurable_fst.comp measurable_snd).add_const _ |>.prodMk
          (measurable_snd.comp measurable_snd))
      · exact congrArg (φ' (testCoordinates A y) * ·) ((e.prod_comp _).symm)
    have hfac (y : PositiveRecord k) (u : Finset (Fin k))
        (hu : ∀ i : Fin k, i ≠ j → W u i = W s i) :
        Q u (shiftAt A (-h j) y) = W u j y * F y := by
      unfold Q F φ'
      rw [shiftAt_val]
      simp only [testCoordinates, A.residue_eq]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [Finset.prod_subtype (p := fun i : Fin k => i ≠ j) _
        (fun i => by simp)]
      simp_rw [shiftAt_add, ← sub_eq_add_neg]
      simp only [sub_self, shiftAt_zero]
      have he : (∏ i : {i : Fin k // i ≠ j}, W u i (shiftAt A (h i - h j) y)) =
          ∏ i : {i : Fin k // i ≠ j}, W s i (shiftAt A (h i - h j) y) :=
        Finset.prod_congr rfl fun i _ => congrFun (hu i i.property) _
      rw [he]
      change φ (y.val.2.1 + ((-h j : ℤ) : ProfiniteInt), y.val.2.2.1) * _ =
        W u j y * (φ (y.val.2.1 + ((-h j : ℤ) : ProfiniteInt), y.val.2.2.1) * _)
      ring
    apply sub_eq_zero.mp
    rw [← integral_sub (hQ (insert j s)) (hQ s),
      ← prefix_integral_shift A t (-h j) (fun y => Q (insert j s) y - Q s y)]
    have he (y : PositiveRecord k) :
        Q (insert j s) (shiftAt A (-h j) y) - Q s (shiftAt A (-h j) y) =
          -((X j y - projectedReading A j y) * F y) := by
      rw [hfac y (insert j s) (fun i hi => by simp [W, hi]), hfac y s (fun _ _ => rfl)]
      simp only [W, Finset.mem_insert_self, ite_true, ite_eq_right hj]
      ring
    simp_rw [he, integral_neg]
    exact neg_eq_zero.mpr (replacement A t j F hF)
  have hAll (s : Finset (Fin k)) :
      (∫ y, Q s y ∂A.prefixModel.M t) = ∫ y, Q ∅ y ∂A.prefixModel.M t := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih => exact (eq_insert s j hj).trans ih
  simpa [Q, W] using hAll Finset.univ

theorem projected_correlation : projectedCorrelationStatement := by
  intro k v A d γ hγ
  let φ (p : ProfiniteInt × Phases k) :=
    residueWeight d.weight d.period p.1 * ∏ j, conj (p.2 j : ℂ)
  have hφ : Measurable φ :=
    ((continuous_residueWeight d.weight d.period).measurable.comp measurable_fst).mul
      (Finset.measurable_fun_prod _ fun j _ =>
        Complex.continuous_conj.measurable.comp
          (measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)))
  have hC : ∀ x, ‖φ x‖ ≤ 1 := by
    intro x
    have hw : ‖residueWeight d.weight d.period x.1‖ ≤ 1 := by
      unfold residueWeight
      apply d.oneBounded
      unfold positiveRepresentative
      split
      · exact d.period.property
      · omega
    unfold φ
    rw [norm_mul, Complex.norm_prod]
    simp only [Complex.norm_conj, Circle.norm_coe, Finset.prod_const_one, mul_one]
    exact hw
  have h := replace_products A ⟨1 / 4, by norm_num⟩ d.shifts d.distinct φ hφ 1 hC
  have hReading (j : Fin k) (y : PositiveRecord k) :
      X j (shiftAt A (d.shifts j) y) = shiftedReading j (d.shifts j) y.val := by
    unfold X
    rw [shiftAt_val]
    simp [centralReading, shiftedReading, shiftBy]
  have hprod (y : PositiveRecord k) (a : Fin k → ℂ) :
      φ (y.val.2.1, y.val.2.2.1) * (∏ j, a j) =
        residueWeight d.weight d.period y.val.2.1 * ∏ j, conj (y.val.2.2.1 j : ℂ) * a j := by
    change (residueWeight d.weight d.period y.val.2.1 *
        ∏ j, conj (y.val.2.2.1 j : ℂ)) * (∏ j, a j) = _
    rw [mul_assoc, ← Finset.prod_mul_distrib]
  unfold PrefixData.expectation
  calc
    _ = ∫ y, φ (y.val.2.1, y.val.2.2.1) *
        ∏ j, projectedReading A j (shiftAt A (d.shifts j) y) ∂A.prefixModel.M ⟨1 / 4, by norm_num⟩ :=
      integral_congr_ae (ae_of_all _ fun y =>
        (hprod y (fun j => shiftedProjectedReading A j (d.shifts j) y)).symm)
    _ = _ := h
    _ = correlation A d := by
      unfold correlation PrefixData.expectation
      apply integral_congr_ae
      exact ae_of_all _ fun y => (hprod y (fun j => X j (shiftAt A (d.shifts j) y))).trans (by
        change residueWeight d.weight d.period y.val.2.1 *
          (∏ j, conj (y.val.2.2.1 j : ℂ) * X j (shiftAt A (d.shifts j) y)) =
            shiftedObservable d.weight d.period d.shifts y.val
        simp only [hReading, shiftedObservable])
    _ = γ := hγ

end
end OrdinaryV89.AffineReplace
