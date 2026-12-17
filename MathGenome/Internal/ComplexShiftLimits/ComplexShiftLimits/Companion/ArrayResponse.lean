import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayResponse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayProjection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DiskEncoding
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace ComplexShiftLimits.Companion.ArrayResponse

open OrdinaryV89.AffineRecords (PositiveRecord)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.CodingModelSpec (PrefixData)
open OrdinaryV89.AffineFieldsSpec (testCoordinates)
open OrdinaryV89
open ArrayProjection

open private invariant_le integral_completed integrable_completed integrable_test
  realWeight realWeight_eq weighted_test conjugate_test from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace

noncomputable section

theorem testField_le_dilationInvariant : ArrayResponseSpec.testFieldSubsetStatement :=
  AffineReference.testField_le_dilationInvariant

theorem centralReading_invariant : ArrayResponseSpec.centralReadingStatement := by
  intro k v e A j
  have hread : Measurable (fun y : PositiveRecord k => y.val.2.2.2 j 1 0) :=
    (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply (1 : ℕ+)).comp
      ((measurable_pi_apply j).comp
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe)))))
  have hm : Measurable (centralReading e j) :=
    measurable_subtype_coe.comp ((DiskEncoding.measurableDecodeReading e).comp hread)
  have hb : ∀ᵐ y ∂reference A, ‖centralReading e j y‖ ≤ 1 :=
    ae_of_all _ fun y => normReadingLeOne e j 1 0 y
  have heq (a : ℕ+) :
      centralReading e j ∘ A.prefixModel.D a =ᵐ[reference A] centralReading e j := by
    filter_upwards [(AffineReference.reference_equivalence A).2.1.ae_le A.readings_ae] with y hy
    change (DiskCodes.decodeReading e ((A.prefixModel.D a y).val.2.2.2 j 1 0) : ℂ) =
      (DiskCodes.decodeReading e (y.val.2.2.2 j 1 0) : ℂ)
    rw [A.dilate_eq]
    change (DiskCodes.decodeReading e (y.val.2.2.2 j (1 * a) 0) : ℂ) = _
    rw [show y.val.2.2.2 j (1 * a) 0 = y.val.2.2.2 j 1 0 by simpa using hy.2 j 1 a 0]
  exact ⟨(AffineReference.measurable_dilationInvariantUnder A univ _).2
    ⟨hm.nullMeasurable, fun a _ => heq a⟩, hb, heq⟩

theorem projectedReading_properties : ArrayResponseSpec.projectedReadingStatement := by
  intro k v e A j
  have hZ : Measurable[testField A] (projectedReading e A j) :=
    stronglyMeasurable_condExp.measurable
  have hX : ∀ᵐ y ∂completedReference A, ‖centralReading e j y‖ ≤ 1 :=
    (centralReading_invariant e A j).2.1
  have hZb : ∀ᵐ y ∂completedReference A, ‖projectedReading e A j y‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := testField A) hX
  have hZD := hZ.mono (testField_le_dilationInvariant A) le_rfl
  exact ⟨hZ, hZb, fun a =>
    ((AffineReference.measurable_dilationInvariantUnder A univ _).1 hZD).2 a (mem_univ a)⟩

theorem replacement : ArrayResponseSpec.replacementStatement := by
  intro k v e A t j F hF
  let μ := completedReference A
  let X := centralReading e j
  let Z := projectedReading e A j
  let R : PositiveRecord k → ℂ := fun y => X y - Z y
  let G : PositiveRecord k → ℂ := fun y => (realWeight t (testCoordinates A y) : ℂ) * F y
  let : IsProbabilityMeasure μ := ⟨(AffineReference.reference_probability A).measure_univ⟩
  -- The prefix density depends only on time, so it can be absorbed into the initial test factor.
  have hG : IsTest A G := weighted_test t hF
  have hGi : Integrable G μ := integrable_completed (integrable_test hG)
  have hD := invariant_le A
  have hT := AffineFields.testField_le_completedSpace A
  have hX := centralReading_invariant e A j
  have hZ := projectedReading_properties e A j
  have hRm : Measurable[dilationInvariant A] R :=
    hX.1.sub (hZ.1.mono (testField_le_dilationInvariant A) le_rfl)
  have hRb : ∀ᵐ y ∂μ, ‖R y‖ ≤ 2 := by
    have hXb : ∀ᵐ y ∂μ, ‖X y‖ ≤ 1 := hX.2.1
    have hZb : ∀ᵐ y ∂μ, ‖Z y‖ ≤ 1 := hZ.2.1
    filter_upwards [hXb, hZb] with y hx hz
    exact (norm_sub_le _ _).trans (by linarith)
  have hRi : Integrable R μ :=
    Integrable.of_bound (hRm.mono hD le_rfl).aestronglyMeasurable 2 hRb
  have hXi : Integrable X μ :=
    Integrable.of_bound (hX.1.mono hD le_rfl).aestronglyMeasurable 1 hX.2.1
  have hZi : Integrable Z μ :=
    Integrable.of_bound (hZ.1.mono hT le_rfl).aestronglyMeasurable 1 hZ.2.1
  have hzero : condExp (testField A) μ R =ᵐ[μ] (fun _ => 0) := by
    refine (condExp_sub hXi hZi _).trans ?_
    have hZm : StronglyMeasurable[testField A] Z := hZ.1.stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (m := testField A) hT hZm hZi]
    change Z - Z =ᵐ[μ] (fun _ => 0)
    exact ae_of_all _ fun y => sub_self _
  have hPG : Measurable[testField A] (project A G) := by
    intro B hB
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨G, hG, B, hB, rfl⟩)
  -- Pull the invariant residual through the first projection and the projected test
  -- through conditioning on the test field.
  let multiplication := ContinuousLinearMap.mul ℝ ℂ
  have hpull := condExp_stronglyMeasurable_bilin_of_bound multiplication hD
    hRm.stronglyMeasurable hGi 2 hRb
  have hpull' := condExp_bilin_of_stronglyMeasurable_right multiplication
    hPG.stronglyMeasurable
    (multiplication.integrable_of_bilin_of_bdd_left 2
      (hRm.mono hD le_rfl).aestronglyMeasurable hRb
      (integrable_condExp (m := dilationInvariant A) (μ := μ) (f := G))) hRi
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
    _ = ∫ y, R y * G y ∂μ := by
      have hR : NullMeasurable R (reference A) := hRm.mono hD le_rfl
      exact (integral_completed
        (hR.aemeasurable.aestronglyMeasurable.mul (integrable_test hG).aestronglyMeasurable)).symm
    _ = ∫ y, R y * project A G y ∂μ := by
      rw [← integral_condExp (m := dilationInvariant A) hD]
      exact integral_congr_ae hpull
    _ = 0 := by
      rw [← integral_condExp (m := testField A) hT]
      calc
        _ = ∫ y, (condExp (testField A) μ R y) * project A G y ∂μ :=
          integral_congr_ae hpull'
        _ = _ := by
          rw [← integral_zero (α := PositiveRecord k) (G := ℂ) (μ := μ)]
          apply integral_congr_ae
          filter_upwards [hzero] with y hy
          rw [hy, zero_mul]

theorem conjugate_replacement : ArrayResponseSpec.conjugateReplacementStatement := by
  intro k v e A t j F hF
  have h := replacement e A t j _ (conjugate_test hF)
  unfold PrefixData.expectation at h ⊢
  change ∫ y, conj (centralReading e j y - projectedReading e A j y) * F y
    ∂A.prefixModel.M t = 0
  change ∫ y, (centralReading e j y - projectedReading e A j y) * conj (F y)
    ∂A.prefixModel.M t = 0 at h
  rw [← Complex.conj_conj (∫ y, conj (centralReading e j y - projectedReading e A j y) * F y
    ∂A.prefixModel.M t), ← integral_conj]
  simp only [map_mul, Complex.conj_conj, h, map_zero]

end

end ComplexShiftLimits.Companion.ArrayResponse
