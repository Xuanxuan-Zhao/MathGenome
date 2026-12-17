import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RecoverArray
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayResponse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ProjectionProduct
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecover
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal

namespace ComplexShiftLimits.Companion.RecoverArray

open OrdinaryV89
open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineModelSpec
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.CodingModelSpec
open ArrayProjectionSpec
open TwoScaleDataSpec

open private shiftAt_add shiftAt_zero shiftAt_val prefix_integral_shift prefix_ac
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private measurable_coefficient measurable_weight norm_weight primeScale dividedCutoff originalCutoff scaled_cutoff
  shift_dilate rowEvent mem_rowEvent measurable_rowEvent
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecover

noncomputable section

set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

theorem backgroundMeasurable : RecoverArraySpec.backgroundMeasurableStatement := by
  intro k v Aux _ A d B P ν C q i
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  simpa only [recoveryWeight, OrdinaryV89.AffineRecoverSpec.recoveryWeight, map_add, map_natCast]
    using @measurable_coefficient k v d _ C.background _ _ _
      C.time_readable C.phases_readable C.residue_readable q i

variable {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (d : CorrelationData k)

private def rowFactor (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) : ℂ :=
  recoveryWeight A d q i y *
    ∏ j, shiftedProjectedReading e A j ((i : ℤ) + (q.val : ℤ) * d.shifts j) y

private theorem rowFactor_measurable (q : Nat.Primes) (i : ℕ) :
    AEStronglyMeasurable (rowFactor e A d q i) (reference A) := by
  apply (measurable_weight A d q i).aestronglyMeasurable.mul
  apply Finset.aestronglyMeasurable_fun_prod
  intro j _
  have hm : NullMeasurable (projectedReading e A j) (reference A) :=
    (((AffineReference.measurable_dilationInvariantUnder A Set.univ _).mp
      ((ArrayResponse.projectedReading_properties e A j).1.mono
        (ArrayResponse.testField_le_dilationInvariant A) le_rfl)).1)
  exact hm.aemeasurable.aestronglyMeasurable.comp_measurePreserving
    (AffineReference.shift_nonsingular A _)

private theorem site_integrable (P : ℕ+) (q : Nat.Primes) (i : ℕ) :
    Integrable ((rowEvent A q i).indicator (rowFactor e A d q i)) (A.prefixModel.M (cutoff P)) := by
  letI := A.prefixModel.probability (cutoff P)
  have hM := prefix_ac A (cutoff P)
  apply (integrable_const (1 : ℝ)).mono'
    (((rowFactor_measurable e A d q i).mono_ac hM).indicator (measurable_rowEvent A q i))
  have hj (j : Fin k) : ∀ᵐ y ∂reference A,
      ‖shiftedProjectedReading e A j ((i : ℤ) + (q.val : ℤ) * d.shifts j) y‖ ≤ 1 :=
    (AffineReference.shift_nonsingular A _).quasiMeasurePreserving.ae
      (p := fun x => ‖projectedReading e A j x‖ ≤ 1)
      (ArrayResponse.projectedReading_properties e A j).2.1
  filter_upwards [hM.ae_le (ae_all_iff.mpr hj)] with y hy
  by_cases h : y ∈ rowEvent A q i
  · rw [indicator_of_mem h, rowFactor, norm_mul, norm_prod]
    calc
      _ ≤ 1 * ∏ j, ‖shiftedProjectedReading e A j ((i : ℤ) + (q.val : ℤ) * d.shifts j) y‖ :=
        mul_le_mul_of_nonneg_right (norm_weight A d q i y)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ ≤ 1 := by
        rw [one_mul]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hy j)
  · simp [indicator_of_notMem h]

private abbrev projectedProduct (y : PositiveRecord k) : ℂ :=
  residueWeight d.weight d.period (A.prefixModel.z y) *
    ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedProjectedReading e A j (d.shifts j) y

private theorem rowFactor_after_dilation (P : ℕ+) (q : Nat.Primes) (i : ℕ)
    (hc : q.val.Coprime d.period.val) :
    (fun x => rowFactor e A d q i (shiftAt A (-(i : ℤ)) (A.prefixModel.D (primeScale q) x)))
      =ᵐ[A.prefixModel.M (dividedCutoff P q)]
    (A.prefixModel.toPrefixData.cutoffEvent originalCutoff).indicator (projectedProduct e A d) := by
  let a := primeScale q
  have hread (j : Fin k) : ∀ᵐ x ∂reference A,
      shiftedProjectedReading e A j ((i : ℤ) + (q.val : ℤ) * d.shifts j)
        (shiftAt A (-(i : ℤ)) (A.prefixModel.D a x)) =
      shiftedProjectedReading e A j (d.shifts j) x := by
    have he := (AffineReference.shift_nonsingular A (d.shifts j)).quasiMeasurePreserving.ae
      ((ArrayResponse.projectedReading_properties e A j).2.2 a)
    filter_upwards [he] with x hx
    simp only [shiftedProjectedReading, Function.comp_apply] at hx ⊢
    rw [shiftAt_add, show (i : ℤ) + (q.val : ℤ) * d.shifts j + -(i : ℤ) =
      (a.val : ℤ) * d.shifts j by dsimp [a, primeScale]; ring, shift_dilate]
    exact hx
  filter_upwards [(prefix_ac A (dividedCutoff P q)).ae_le (ae_all_iff.mpr hread)] with x hx
  let y := shiftAt A (-(i : ℤ)) (A.prefixModel.D a x)
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  have hu : A.prefixModel.u y = (q.val : ℝ) * A.prefixModel.u x := by
    dsimp [y]
    rw [A.time_eq (shiftAt A _ _), shiftAt_val]
    change time (A.prefixModel.D a x).val = _
    rw [← A.time_eq, A.prefixModel.dilate_u]
    rfl
  have hz : A.prefixModel.z y + (i : ProfiniteInt) =
      (q.val : ProfiniteInt) * x.val.2.1 := by
    rw [A.residue_eq]
    dsimp [y]
    rw [shiftAt_val]
    change (A.prefixModel.D a x).val.2.1 + ((-(i : ℤ)) : ProfiniteInt) + (i : ProfiniteInt) = _
    simp only [Int.cast_natCast, neg_add_cancel_right]
    rw [← A.residue_eq, A.prefixModel.dilate_z, A.residue_eq]
    rfl
  have hphase (j : Fin k) :
      conj (y.val.2.2.1 j : ℂ) * conj (v.seq j q.val) = conj (x.val.2.2.1 j : ℂ) := by
    dsimp [y]
    rw [shiftAt_val]
    change conj ((A.prefixModel.D a x).val.2.2.1 j : ℂ) * _ = _
    rw [A.dilate_eq]
    change conj (((phase v j a)⁻¹ * x.val.2.2.1 j : Circle) : ℂ) *
      conj (phase v j a : ℂ) = _
    rw [← map_mul, ← Circle.coe_mul]
    rw [mul_comm _ (x.val.2.2.1 j), mul_assoc, inv_mul_cancel, mul_one]
  have hres :
      (q.val : ZMod d.period.val)⁻¹ * ProfiniteInt.residue d.period.val
        (A.prefixModel.z y + (i : ProfiniteInt)) = ProfiniteInt.residue d.period.val x.val.2.1 := by
    rw [hz, map_mul, map_natCast, ← mul_assoc, ZMod.inv_mul_of_unit, one_mul]
    exact ⟨ZMod.unitOfCoprime q.val hc, ZMod.coe_unitOfCoprime _ _⟩
  have htime : A.prefixModel.u y ≤ (q.val : ℝ) / 4 ↔
      x ∈ A.prefixModel.toPrefixData.cutoffEvent originalCutoff := by
    change A.prefixModel.u y ≤ (q.val : ℝ) / 4 ↔ A.prefixModel.u x ≤ 1 / 4
    rw [hu, div_eq_mul_one_div]
    exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr q.property.pos)
  have hx' (j : Fin k) : shiftedProjectedReading e A j
      ((i : ℤ) + (q.val : ℤ) * d.shifts j) y = shiftedProjectedReading e A j (d.shifts j) x := hx j
  change rowFactor e A d q i y = _
  simp only [rowFactor, recoveryWeight, OrdinaryV89.AffineRecoverSpec.recoveryWeight, hres, hphase, hx']
  by_cases h : x ∈ A.prefixModel.toPrefixData.cutoffEvent originalCutoff
  · rw [ite_eq_left (htime.mpr h), indicator_of_mem h]
    simp only [projectedProduct, A.residue_eq, residueWeight, Finset.prod_mul_distrib]
    ac_rfl
  · rw [ite_eq_right (htime.not.mpr h), indicator_of_notMem h, zero_mul]

private theorem site_integral (P : ℕ+) (q : Nat.Primes) (i : ℕ) (hq : q.val ≤ 2 * P.val)
    (hc : q.val.Coprime d.period.val) (γ : ℂ)
    (hγ : A.prefixModel.toPrefixData.expectation originalCutoff (projectedProduct e A d) = γ) :
    (∫ y, (rowEvent A q i).indicator (rowFactor e A d q i) y ∂A.prefixModel.M (cutoff P)) =
      (1 / (2 * (P.val : ℂ))) * γ := by
  let T := cutoff P
  let t := dividedCutoff P q
  let a := primeScale q
  let E := A.prefixModel.toPrefixData.phase a
  let F := rowFactor e A d q i ∘ shiftAt A (-(i : ℤ))
  have hE := OrdinaryV89.CodingModel.measurable_phase A.prefixModel.toPrefixData a
  have hf : AEStronglyMeasurable F (reference A) :=
    (rowFactor_measurable e A d q i).comp_measurePreserving (AffineReference.shift_nonsingular A _)
  have hm : Measure.map (A.prefixModel.D a) (A.prefixModel.M t) =
      (q.val : ℝ≥0∞) • (A.prefixModel.M T).restrict E := by
    rw [A.prefixModel.dilation_law, scaled_cutoff, ProbabilityTheory.cond,
      phase_mass, inv_inv]
    rfl
  have hmap : AEStronglyMeasurable F (Measure.map (A.prefixModel.D a) (A.prefixModel.M t)) := by
    rw [hm]
    exact hf.mono_ac ((Measure.AbsolutelyContinuous.rfl.smul_left _).trans
      ((Measure.restrict_le_self.absolutelyContinuous).trans (prefix_ac A T)))
  have hi : (∫ x, F (A.prefixModel.D a x) ∂A.prefixModel.M t) =
      (q.val : ℂ) * (∫ y, (rowEvent A q i).indicator (rowFactor e A d q i) y ∂A.prefixModel.M T) := by
    rw [← integral_map (A.prefixModel.measurable_D a).aemeasurable hmap, hm,
      integral_smul_measure, ← integral_indicator hE]
    rw [← prefix_integral_shift A T (i : ℤ) (E.indicator F)]
    have hp (y : PositiveRecord k) : (E.indicator F) (shiftAt A (i : ℤ) y) =
        (rowEvent A q i).indicator (rowFactor e A d q i) y := by
      by_cases hy : y ∈ rowEvent A q i
      · rw [indicator_of_mem hy, indicator_of_mem (show shiftAt A (i : ℤ) y ∈ E from hy)]
        dsimp [F]
        rw [shiftAt_add, neg_add_cancel, shiftAt_zero]
      · rw [indicator_of_notMem hy,
          indicator_of_notMem (show shiftAt A (i : ℤ) y ∉ E from hy)]
    simp_rw [hp]
    simp [Complex.real_smul]
  have hle : originalCutoff.val ≤ t.val := by
    change (1 / 4 : ℝ) ≤ (P.val : ℝ) / (2 * (q.val : ℝ))
    have hqr : (q.val : ℝ) ≤ 2 * (P.val : ℝ) := by exact_mod_cast hq
    rw [le_div_iff₀ (by positivity [q.property.pos] : 0 < 2 * (q.val : ℝ))]
    linarith
  have ht := OrdinaryV89.CodingRaw.prefixDensity A.prefixModel.toPrefixData originalCutoff t hle
  have hcut : (∫ x, ((A.prefixModel.toPrefixData.cutoffEvent originalCutoff).indicator
      (projectedProduct e A d)) x ∂A.prefixModel.M t) =
      (((1 / 4 : ℝ) / t.val : ℝ) : ℂ) * γ := by
    have hs : MeasurableSet (A.prefixModel.toPrefixData.cutoffEvent originalCutoff) :=
      A.prefixModel.measurable_u measurableSet_Iic
    rw [integral_indicator hs]
    have he := hγ
    change (∫ y, projectedProduct e A d y ∂A.prefixModel.M originalCutoff) = γ at he
    rw [ht, integral_smul_measure, ENNReal.toReal_ofReal (div_pos t.property originalCutoff.property).le,
      Complex.real_smul] at he
    rw [← he]
    push_cast
    rw [← mul_assoc]
    have htn : (t.val : ℂ) ≠ 0 := by exact_mod_cast t.property.ne'
    field_simp
  have hval : (∫ x, F (A.prefixModel.D a x) ∂A.prefixModel.M t) =
      (((1 / 4 : ℝ) / t.val : ℝ) : ℂ) * γ :=
    (integral_congr_ae (rowFactor_after_dilation e A d P q i hc)).trans hcut
  -- Divide out the phase mass normalization using the positive prime.
  have hqn : (q.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  apply mul_left_cancel₀ hqn
  rw [← hi, hval]
  change (((1 / 4 : ℝ) / ((P.val : ℝ) / (2 * (q.val : ℝ))) : ℝ) : ℂ) * γ = _
  push_cast
  have hPn : (P.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.property.ne'
  field_simp
  ring

theorem recoverCorrelation : RecoverArraySpec.recoverCorrelationStatement := by
  intro k v Aux _ e A d P J ν _ q hq hc γ hγ offset
  classical
  let ψ : ZMod d.period.val → ℂ := fun r => d.weight (positiveRepresentative d.period r)
  have hγZ : A.prefixModel.toPrefixData.expectation originalCutoff
      (projectedProduct e A d) = γ :=
    ProjectionProduct.periodicCorrelation e A d.shifts d.distinct d.period ψ γ hγ
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  letI : NeZero (P * J).val := ⟨(P * J).property.ne'⟩
  let T := cutoff P
  letI := A.prefixModel.probability T
  let L := (P * J).val
  let f (i : Fin L) := (rowEvent A q (offset + i.val)).indicator (rowFactor e A d q (offset + i.val))
  have he (x : Sample k Aux) :
      rowMean ℂ P J q (A.prefixModel.z x.1 + (offset : ProfiniteInt))
        (fun i => rowFactor e A d q (offset + i.val) x.1) =
        ((q.val : ℂ) / (L : ℂ)) * ∑ i : Fin L, f i x.1 := by
    unfold rowMean AffinePredictionSpec.rowMean CodingRowsSpec.rowAverage CodingRowsSpec.rowIndices
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_assoc, ← Nat.cast_add]
    by_cases hm : x.1 ∈ rowEvent A q (offset + i.val)
    · rw [ite_eq_left ((mem_rowEvent A q _ x.1).mp hm),
        show f i x.1 = _ from indicator_of_mem hm _]
    · rw [ite_eq_right (mt (mem_rowEvent A q _ x.1).mpr hm),
        show f i x.1 = _ from indicator_of_notMem hm _]
  change (∫ x, rowMean ℂ P J q (A.prefixModel.z x.1 + (offset : ProfiniteInt))
    (fun i => rowFactor e A d q (offset + i.val) x.1) ∂law A P ν) = _
  simp_rw [he]
  rw [integral_const_mul]
  change _ * (∫ x, (∑ i : Fin L, f i x.1) ∂(A.prefixModel.M T).prod ν) = _
  rw [integral_fun_fst (μ := A.prefixModel.M T) (ν := ν) (fun y => ∑ i : Fin L, f i y),
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_finsetSum _ (fun i _ => site_integrable e A d P q (offset + i.val))]
  have hq' : q.val ≤ 2 * P.val := by
    have h : q.val ∈ Finset.Ioc P.val (2 * P.val) := Finset.mem_subtype.mp hq
    exact (Finset.mem_Ioc.mp h).2
  simp_rw [show ∀ i : Fin L, (∫ y, f i y ∂A.prefixModel.M T) =
    (1 / (2 * (P.val : ℂ))) * γ from fun i => site_integral e A d P q (offset + i.val) hq' hc γ hγZ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P * J).property.ne'
  field_simp


end

end ComplexShiftLimits.Companion.RecoverArray
