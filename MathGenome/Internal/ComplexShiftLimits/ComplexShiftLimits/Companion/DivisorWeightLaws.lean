import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.DivisorWeightLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.DivisorWeights
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Weights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory OrdinaryV89
open scoped ENNReal

namespace ComplexShiftLimits.Companion.DivisorWeightLaws

open CodingModelSpec (PrefixModel scaleCutoff)
open CodingObservableSpec (shift)
open DivisorWeights

noncomputable section

universe u

theorem weight_properties : DivisorWeightLawsSpec.weightProperties :=
  ShiftLimits.Coding.Weights.weight_properties

theorem dilation : DivisorWeightLawsSpec.dilation :=
  ShiftLimits.Coding.Weights.dilation

theorem product : DivisorWeightLawsSpec.product :=
  ShiftLimits.Coding.Weights.product

theorem single_divisor : DivisorWeightLawsSpec.singleDivisor :=
  ShiftLimits.Coding.Weights.single_divisor

open private phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

variable {Ω : Type u} [MeasurableSpace Ω]

private theorem phase_at_shift (A : PrefixModel Ω) (i : ℤ) (x : Ω) :
    A.z (shift A i x) = A.z x + (i : ProfiniteInt) := by
  have hAdd (j k : ℤ) (y : Ω) : shift A (j + k) y = shift A j (shift A k y) := by
    simp only [shift, zpow_add, Equiv.Perm.mul_apply]
  have hNat (n : ℕ) (y : Ω) : A.z (shift A (n : ℤ) y) = A.z y + (n : ProfiniteInt) := by
    induction n with
    | zero => simp [shift]
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, hAdd,
        show shift A 1 (shift A (n : ℤ) y) = A.S (shift A (n : ℤ) y) by simp [shift],
        A.shift_z, ih, Nat.cast_succ, add_assoc]
  cases i with
  | ofNat n => exact hNat n x
  | negSucc n =>
    have h := hNat (n + 1) (shift A (-(↑(n + 1) : ℤ)) x)
    rw [← hAdd, add_neg_cancel] at h
    have he : A.z x = A.z (shift A (Int.negSucc n) x) + ((n + 1 : ℕ) : ProfiniteInt) := by
      simpa only [shift, zpow_zero, Equiv.Perm.one_apply, Int.negSucc_eq, Nat.cast_succ] using h
    rw [Int.cast_negSucc, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq he.symm

theorem prefix_conditioning : DivisorWeightLawsSpec.prefixConditioning.{u} := by
  classical
  intro Ω _ A t P π w i f hf
  let μ := A.M t
  let Z : Ω → ProfiniteInt := fun x => A.z x + (i : ProfiniteInt)
  let E (a : ℕ+) : Set Ω := {x | ProfiniteInt.Divides (a : ℕ) (Z x)}
  let g (a : ℕ+) (x : Ω) := w.toFun (quotient a (Z x)) * f x
  have hZ : Measurable Z := A.measurable_z.add_const _
  have hpre (a : ℕ+) : E a = shift A i ⁻¹' A.toPrefixData.phase a := by
    ext x
    change ProfiniteInt.Divides (a : ℕ) (Z x) ↔
      ProfiniteInt.Divides (a : ℕ) (A.z (shift A i x))
    rw [phase_at_shift]
  have hpres := (CodingObservable.shift_preserves A i).1 t
  have hphase (a : ℕ+) := CodingModel.measurable_phase A.toPrefixData a
  have hE (a : ℕ+) : MeasurableSet (E a) := hpre a ▸ hpres.measurable (hphase a)
  have hmass (a : ℕ+) : μ (E a) = (a.val : ℝ≥0∞)⁻¹ := by
    rw [hpre, hpres.measure_preimage (hphase a).nullMeasurableSet, phase_mass]
  have hfun (x : Ω) :
      DivisorWeightsSpec.weightValue π w (Z x) * f x =
        ∑ a ∈ π.mass.support, ((a : ℕ) : ℝ) * π.mass a * (E a).indicator (g a) x := by
    rw [DivisorWeightsSpec.weightValue, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hx : x ∈ E a
    · have hx' : ProfiniteInt.Divides (a : ℕ) (Z x) := hx
      rw [ite_eq_left hx', Set.indicator_of_mem hx]
      change (((a : ℕ) : ℝ) * π.mass a * w.toFun (quotient a (Z x))) * f x =
        ((a : ℕ) : ℝ) * π.mass a * (w.toFun (quotient a (Z x)) * f x)
      rw [mul_assoc]
    · have hx' : ¬ProfiniteInt.Divides (a : ℕ) (Z x) := hx
      simp [hx', Set.indicator_of_notMem hx]
  have hg (a : ℕ+) : Integrable (g a) μ := by
    apply hf.bdd_mul (c := 1)
      (w.measurable.comp ((measurable_quotient a).comp hZ)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖w.toFun (quotient a (Z x))‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (w.bounds _).1]
      exact (w.bounds _).2
  change (∫ x, DivisorWeightsSpec.weightValue π w (Z x) * f x ∂μ) =
    ∑ a ∈ π.mass.support, π.mass a * (∫ x, g a x ∂cond μ (E a))
  simp_rw [hfun]
  rw [integral_finsetSum π.mass.support (fun a _ =>
    ((hg a).indicator (hE a)).const_mul _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul, integral_indicator (hE a), ProbabilityTheory.cond,
    hmass, inv_inv, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  ring

theorem prefix_dilation : DivisorWeightLawsSpec.prefixDilation.{u} := by
  classical
  intro Ω _ A t P π w f hf
  have h := prefix_conditioning A t π w 0 f hf
  simp only [Int.cast_zero, add_zero] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro a _
  let s : CodingModelSpec.Cutoff :=
    ⟨t.val / (a.val : ℝ), div_pos t.property (Nat.cast_pos.mpr a.property)⟩
  have hs : scaleCutoff a s = t := by
    apply Subtype.ext
    change (a.val : ℝ) * (t.val / (a.val : ℝ)) = t.val
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr a.ne_zero)
  have hlaw : Measure.map (A.D a) (A.M s) = cond (A.M t) (A.toPrefixData.phase a) := by
    rw [A.dilation_law, hs]
  congr 1
  change (∫ x, w.toFun (DivisorWeightsSpec.quotientValue a (A.z x)) * f x
    ∂cond (A.M t) (A.toPrefixData.phase a)) =
      ∫ x, w.toFun (A.z x) * f (A.D a x) ∂A.M s
  have hmeas : AEStronglyMeasurable
      (fun x => w.toFun (DivisorWeightsSpec.quotientValue a (A.z x)) * f x)
      (Measure.map (A.D a) (A.M s)) := by
    rw [hlaw]
    apply AEStronglyMeasurable.mul
    · exact (w.measurable.comp ((measurable_quotient a).comp A.measurable_z)).aestronglyMeasurable
    · exact hf.aestronglyMeasurable.mono_ac cond_absolutelyContinuous
  rw [← hlaw, integral_map (A.measurable_D a).aemeasurable hmeas]
  simp only [A.dilate_z, show DivisorWeightsSpec.quotientValue = quotient from rfl, quotient_mul]

end

end ComplexShiftLimits.Companion.DivisorWeightLaws
