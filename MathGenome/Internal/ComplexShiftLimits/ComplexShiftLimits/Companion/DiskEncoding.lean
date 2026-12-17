import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DiskCodes
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DiskEncoding
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace ComplexShiftLimits.Companion.DiskEncoding

open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords
open DiskCodes

noncomputable section

theorem diskCircleEquiv : DiskEncodingSpec.diskCircleEquivStatement := by
  have diskClosed : IsClosed K := isClosed_le continuous_norm continuous_const
  let : PolishSpace K := diskClosed.polishSpace
  let : PolishSpace Circle := (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  have circleInjection : Function.Injective (fun x : ℝ => Circle.exp (Real.arctan x)) := by
    intro x y h
    have arg_exp (t : ℝ) : Complex.arg (Circle.exp (Real.arctan t) : ℂ) = Real.arctan t :=
      Circle.arg_exp
        (lt_trans (by linarith [Real.pi_pos]) (Real.neg_pi_div_two_lt_arctan t))
        ((Real.arctan_lt_pi_div_two t).le.trans (by linarith [Real.pi_pos]))
    apply Real.arctan_injective
    simpa only [arg_exp] using congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
  let : Uncountable Circle := circleInjection.uncountable
  have diskInjection : Function.Injective
      (fun x : Circle => (⟨(x : ℂ), (Circle.norm_coe x).le⟩ : K)) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : K => (z : ℂ)) h)
  let : Uncountable K := diskInjection.uncountable
  exact ⟨PolishSpace.measurableEquivOfNotCountable (not_countable (α := K)) (not_countable (α := Circle))⟩

theorem measurableEncodeReading (e : K ≃ᵐ Circle) : Measurable (encodeReading e) :=
  e.measurable.subtype_coe.subtype_mk

theorem measurableDecodeReading (e : K ≃ᵐ Circle) : Measurable (decodeReading e) := by
  let s : Set K := {x | ‖(x : ℂ)‖ = 1}
  have hs : MeasurableSet s :=
    measurableSet_eq_fun (continuous_norm.measurable.comp measurable_subtype_coe) measurable_const
  have hf : Measurable (fun x : s =>
      e.symm (⟨(x.val : ℂ), mem_sphere_zero_iff_norm.mpr x.property⟩ : Circle)) :=
    e.symm.measurable.comp (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  exact hf.dite measurable_const hs

private theorem measurableReadingsMap {k : ℕ} {f : K → K} (hf : Measurable f) :
    Measurable (fun y : PositiveRecord k =>
      ((y.val.1, y.val.2.1, y.val.2.2.1,
        fun j a b => f (y.val.2.2.2 j a b)) : Record k)) := by
  have hy : Measurable (Subtype.val : PositiveRecord k → Record k) := measurable_subtype_coe
  refine hy.fst.prodMk (hy.snd.fst.prodMk (hy.snd.snd.fst.prodMk ?_))
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  exact hf.comp ((measurable_pi_apply b).comp
    ((measurable_pi_apply a).comp ((measurable_pi_apply j).comp hy.snd.snd.snd)))

theorem measurableEncode : DiskEncodingSpec.measurableEncodeStatement :=
  fun e => (measurableReadingsMap (measurableEncodeReading e)).subtype_mk

theorem measurableDecode : DiskEncodingSpec.measurableDecodeStatement :=
  fun e => (measurableReadingsMap (measurableDecodeReading e)).subtype_mk

theorem decodeEncodeReading (e : K ≃ᵐ Circle) (x : K) : decodeReading e (encodeReading e x) = x := by
  unfold decodeReading DiskCodesSpec.decodeReading
  have hx : ‖(encodeReading e x : ℂ)‖ = 1 := Circle.norm_coe (e x)
  rw [dite_eq_left hx]
  exact e.symm_apply_apply x

theorem encodeDecodeReading (e : K ≃ᵐ Circle) (x : K) (hx : ‖(x : ℂ)‖ = 1) :
    encodeReading e (decodeReading e x) = x := by
  unfold decodeReading DiskCodesSpec.decodeReading
  rw [dite_eq_left hx]
  apply Subtype.ext
  exact congrArg (fun z : Circle => (z : ℂ)) (e.apply_symm_apply ⟨(x : ℂ), mem_sphere_zero_iff_norm.mpr hx⟩)

theorem decodeEncode : DiskEncodingSpec.decodeEncodeStatement := by
  intro k e y
  apply Subtype.ext
  apply congrArg (fun r : Readings k => (y.val.1, y.val.2.1, y.val.2.2.1, r))
  funext j a b
  exact decodeEncodeReading e (y.val.2.2.2 j a b)

theorem encodeUnit : DiskEncodingSpec.encodeUnitStatement :=
  fun e y j a b => Circle.norm_coe (e (y.val.2.2.2 j a b))

theorem encodeDecode : DiskEncodingSpec.encodeDecodeStatement := by
  intro k e y hy
  apply Subtype.ext
  apply congrArg (fun r : Readings k => (y.val.1, y.val.2.1, y.val.2.2.1, r))
  funext j a b
  exact encodeDecodeReading e (y.val.2.2.2 j a b) (hy j a b)

private theorem scaleTime_mem_Ioo (r : ℝ) (hr : 0 < r) (u : unitInterval)
    (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1) :
    0 < (scaleTime r hr u : ℝ) ∧ (scaleTime r hr u : ℝ) < 1 := by
  have hprod : 0 < r * (u : ℝ) := mul_pos hr hu.1
  have hwidth : 0 < 1 - (u : ℝ) := sub_pos.mpr hu.2
  have hdenom : 0 < 1 - (u : ℝ) + r * (u : ℝ) := add_pos hwidth hprod
  change 0 < r * (u : ℝ) / _ ∧ r * (u : ℝ) / _ < 1
  exact ⟨div_pos hprod hdenom, (div_lt_one hdenom).2 (by linarith)⟩

theorem shiftCommutes : DiskEncodingSpec.shiftCommutesStatement := by
  intro k e i y
  exact ⟨y.property, rfl, rfl⟩

theorem dilateCommutes : DiskEncodingSpec.dilateCommutesStatement := by
  intro k e v c y
  exact ⟨scaleTime_mem_Ioo (c : ℝ) (Nat.cast_pos.mpr c.property) y.val.1 y.property, rfl, rfl⟩

theorem reverseDilationCommutes : DiskEncodingSpec.reverseDilationCommutesStatement := by
  intro k e v c y
  exact ⟨scaleTime_mem_Ioo ((c : ℝ)⁻¹) (inv_pos.mpr (Nat.cast_pos.mpr c.property))
    y.val.1 y.property, rfl, rfl⟩

end

end ComplexShiftLimits.Companion.DiskEncoding
