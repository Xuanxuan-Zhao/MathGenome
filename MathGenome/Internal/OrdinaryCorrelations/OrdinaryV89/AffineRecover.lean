import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecover
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal

namespace OrdinaryV89.AffineRecover

open AffineRecords AffineModelSpec AffineFieldsSpec CodingModelSpec AffinePredictionSpec

open private shiftAt_add shiftAt_zero shiftAt_val prefix_integral_shift prefix_ac
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

noncomputable section

set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

abbrev recoveryWeight : AffineRecoverSpec.recoveryWeightType := @AffineRecoverSpec.recoveryWeight

variable {k : ℕ} {v : Factors k} (A : Model v) (d : CorrelationData k)

private theorem measurable_coefficient {Ω : Type*} [MeasurableSpace Ω]
    {u : Ω → ℝ} {ζ : Ω → Phases k} {r : Ω → ZMod d.period.val}
    (hu : Measurable u) (hζ : Measurable ζ) (hr : Measurable r)
    (q : Nat.Primes) (i : ℕ) :
    Measurable (fun y =>
      if u y ≤ (q.val : ℝ) / 4 then
        d.weight (positiveRepresentative d.period
          ((q.val : ZMod d.period.val)⁻¹ * (r y + (i : ZMod d.period.val)))) *
          ∏ j, conj (ζ y j : ℂ) * conj (v.seq j q.val)
      else 0) := by
  apply Measurable.ite (hu measurableSet_Iic) _ measurable_const
  apply Measurable.mul
  · exact (measurable_of_countable (fun r : ZMod d.period.val =>
      d.weight (positiveRepresentative d.period ((q.val : ZMod d.period.val)⁻¹ * (r + i))))).comp hr
  · apply Finset.measurable_prod
    intro j _
    exact (Complex.continuous_conj.measurable.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply j).comp hζ))).mul
      measurable_const

theorem background_measurable : AffineRecoverSpec.backgroundMeasurableStatement := by
  intro k v Aux _ A d B P J ν C q i
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  simpa only [AffineRecoverSpec.recoveryWeight, map_add, map_natCast] using
    @measurable_coefficient k v d _ C.background _ _ _
      C.time_readable C.phases_readable C.residue_readable q i.val

private theorem measurable_weight (q : Nat.Primes) (i : ℕ) :
    Measurable (recoveryWeight A d q i) := by
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  have hζ : Measurable (fun y : PositiveRecord k => y.val.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))
  unfold recoveryWeight AffineRecoverSpec.recoveryWeight
  simp only [map_add, map_natCast]
  exact measurable_coefficient (v := v) d A.prefixModel.measurable_u hζ
      ((ProfiniteInt.continuous_residue d.period.val).measurable.comp A.prefixModel.measurable_z) q i

private theorem norm_weight (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) :
    ‖recoveryWeight A d q i y‖ ≤ 1 := by
  letI : NeZero d.period.val := ⟨d.period.property.ne'⟩
  unfold recoveryWeight AffineRecoverSpec.recoveryWeight
  split_ifs
  · rw [norm_mul, norm_prod]
    simpa only [norm_mul, Complex.norm_conj, Circle.norm_coe, v.unit _ _ q.property.pos,
      mul_one, Finset.prod_const_one] using
      d.oneBounded (positiveRepresentative d.period
        ((q.val : ZMod d.period.val)⁻¹ *
          ProfiniteInt.residue d.period.val (A.prefixModel.z y + (i : ProfiniteInt))))
        (by unfold positiveRepresentative; split_ifs with h; exacts
          [d.period.property, Nat.pos_of_ne_zero h])
  · simp

private def factor (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) : ℂ :=
  recoveryWeight A d q i y *
    ∏ j, shiftedProjectedReading A j ((i : ℤ) + (q.val : ℤ) * d.shifts j) y

private theorem projected_aestronglyMeasurable (j : Fin k) (l : ℤ) :
    AEStronglyMeasurable (shiftedProjectedReading A j l) (reference A) := by
  have h := ((AffineReference.measurable_dilationInvariantUnder A Set.univ
    (projectedReading A j)).mp (Measurable.mono
      (AffineReference.projectedReading_properties A j).1
      (AffineReference.testField_le_dilationInvariant A) le_rfl)).1
  have hm : AEMeasurable (projectedReading A j) (reference A) := by
    exact (show NullMeasurable (projectedReading A j) (reference A) from h).aemeasurable
  exact hm.aestronglyMeasurable.comp_measurePreserving (AffineReference.shift_nonsingular A l)

private theorem factor_measurable (q : Nat.Primes) (i : ℕ) :
    AEStronglyMeasurable (factor A d q i) (reference A) :=
  (measurable_weight A d q i).aestronglyMeasurable.mul
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ =>
      projected_aestronglyMeasurable A j ((i : ℤ) + (q.val : ℤ) * d.shifts j))

private theorem factor_bound (q : Nat.Primes) (i : ℕ) :
    ∀ᵐ y ∂reference A, ‖factor A d q i y‖ ≤ 1 := by
  have hj (j : Fin k) : ∀ᵐ y ∂reference A,
      ‖shiftedProjectedReading A j ((i : ℤ) + (q.val : ℤ) * d.shifts j) y‖ ≤ 1 :=
    (AffineReference.shift_nonsingular A ((i : ℤ) + (q.val : ℤ) * d.shifts j)).quasiMeasurePreserving.ae
      (p := fun x => ‖projectedReading A j x‖ ≤ 1)
      (AffineReference.projectedReading_properties A j).2.1
  filter_upwards [ae_all_iff.mpr hj] with y hy
  rw [factor, norm_mul, norm_prod]
  have hp : (∏ j, ‖shiftedProjectedReading A j
      ((i : ℤ) + (q.val : ℤ) * d.shifts j) y‖) ≤ 1 := by
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hy j)
  calc
    _ ≤ 1 * (∏ j, ‖shiftedProjectedReading A j
        ((i : ℤ) + (q.val : ℤ) * d.shifts j) y‖) :=
      mul_le_mul_of_nonneg_right (norm_weight A d q i y)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ ≤ 1 := by simpa only [one_mul] using hp

private abbrev primeScale (q : Nat.Primes) : ℕ+ := ⟨q.val, q.property.pos⟩

private abbrev dividedCutoff (P : ℕ+) (q : Nat.Primes) : Cutoff :=
  ⟨(P.val : ℝ) / (2 * (q.val : ℝ)),
    div_pos (Nat.cast_pos.mpr P.property) (by positivity [q.property.pos])⟩

private abbrev originalCutoff : Cutoff := ⟨1 / 4, by norm_num⟩

private theorem scaled_cutoff (P : ℕ+) (q : Nat.Primes) :
    scaleCutoff (primeScale q) (dividedCutoff P q) = cutoff P := by
  apply Subtype.ext
  change (q.val : ℝ) * ((P.val : ℝ) / (2 * (q.val : ℝ))) = (P.val : ℝ) / 2
  have hn : (q.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  field_simp

private theorem shift_dilate (a : ℕ+) (h : ℤ) (y : PositiveRecord k) :
    shiftAt A ((a.val : ℤ) * h) (A.prefixModel.D a y) =
      A.prefixModel.D a (shiftAt A h y) := by
  apply Subtype.ext
  rw [shiftAt_val, A.dilate_eq, A.dilate_eq, shiftAt_val]
  simp only [shiftBy, dilate, Int.cast_mul, Int.cast_natCast,
    mul_add, Prod.mk.injEq, true_and]
  funext j b l
  push_cast
  rw [mul_assoc]

private abbrev rowEvent (q : Nat.Primes) (i : ℕ) : Set (PositiveRecord k) :=
  (shiftAt A (i : ℤ)) ⁻¹' A.prefixModel.toPrefixData.phase (primeScale q)

private theorem mem_rowEvent (q : Nat.Primes) (i : ℕ) (y : PositiveRecord k) :
    letI : NeZero q.val := ⟨q.property.ne_zero⟩
    y ∈ rowEvent A q i ↔
      ProfiniteInt.Divides q.val (A.prefixModel.z y + (i : ProfiniteInt)) := by
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  change ProfiniteInt.Divides q.val (A.prefixModel.z (shiftAt A (i : ℤ) y)) ↔ _
  rw [A.residue_eq, shiftAt_val, A.residue_eq]
  simp [shiftBy]

private theorem measurable_rowEvent (q : Nat.Primes) (i : ℕ) :
    MeasurableSet (rowEvent A q i) :=
  (AffineReference.shift_nonsingular A _).measurable
    (OrdinaryV89.CodingModel.measurable_phase A.prefixModel.toPrefixData (primeScale q))

private theorem site_integrable (P : ℕ+) (q : Nat.Primes) (i : ℕ) :
    Integrable ((rowEvent A q i).indicator (factor A d q i)) (A.prefixModel.M (cutoff P)) := by
  letI := A.prefixModel.probability (cutoff P)
  apply (integrable_const (1 : ℝ)).mono'
    (((factor_measurable A d q i).mono_ac (prefix_ac A (cutoff P))).indicator
      (measurable_rowEvent A q i))
  filter_upwards [(prefix_ac A (cutoff P)).ae_le (factor_bound A d q i)] with y hy
  by_cases hm : y ∈ rowEvent A q i
  · simpa [indicator_of_mem hm] using hy
  · simp [indicator_of_notMem hm]


private abbrev projectedProduct (y : PositiveRecord k) : ℂ :=
  residueWeight d.weight d.period y.val.2.1 *
    ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedProjectedReading A j (d.shifts j) y

private theorem factor_after_dilation (P : ℕ+) (q : Nat.Primes) (i : ℕ)
    (hc : q.val.Coprime d.period.val) :
    (fun x => factor A d q i (shiftAt A (-(i : ℤ)) (A.prefixModel.D (primeScale q) x)))
      =ᵐ[A.prefixModel.M (dividedCutoff P q)]
    (A.prefixModel.toPrefixData.cutoffEvent originalCutoff).indicator (projectedProduct A d) := by
  let a := primeScale q
  have hread (j : Fin k) : ∀ᵐ x ∂reference A,
      shiftedProjectedReading A j ((i : ℤ) + (q.val : ℤ) * d.shifts j)
        (shiftAt A (-(i : ℤ)) (A.prefixModel.D a x)) =
      shiftedProjectedReading A j (d.shifts j) x := by
    have he := (AffineReference.shift_nonsingular A (d.shifts j)).quasiMeasurePreserving.ae
      ((AffineReference.projectedReading_properties A j).2.2 a)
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
  have hx' (j : Fin k) : shiftedProjectedReading A j
      ((i : ℤ) + (q.val : ℤ) * d.shifts j) y = shiftedProjectedReading A j (d.shifts j) x := hx j
  change factor A d q i y = _
  simp only [factor, recoveryWeight, AffineRecoverSpec.recoveryWeight, hres, hphase, hx']
  by_cases h : x ∈ A.prefixModel.toPrefixData.cutoffEvent originalCutoff
  · rw [ite_eq_left (htime.mpr h), indicator_of_mem h]
    simp only [projectedProduct, residueWeight, Finset.prod_mul_distrib]
    ac_rfl
  · rw [ite_eq_right (htime.not.mpr h), indicator_of_notMem h, zero_mul]

private theorem site_integral (P : ℕ+) (q : Nat.Primes) (i : ℕ) (hq : q.val ≤ 2 * P.val)
    (hc : q.val.Coprime d.period.val) (γ : ℂ) (hγ : correlation A d = γ) :
    (∫ y, (rowEvent A q i).indicator (factor A d q i) y ∂A.prefixModel.M (cutoff P)) =
      (1 / (2 * (P.val : ℂ))) * γ := by
  let T := cutoff P
  let t := dividedCutoff P q
  let a := primeScale q
  let E := A.prefixModel.toPrefixData.phase a
  let F := factor A d q i ∘ shiftAt A (-(i : ℤ))
  have hE := OrdinaryV89.CodingModel.measurable_phase A.prefixModel.toPrefixData a
  have hf : AEStronglyMeasurable F (reference A) :=
    (factor_measurable A d q i).comp_measurePreserving (AffineReference.shift_nonsingular A _)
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
      (q.val : ℂ) * (∫ y, (rowEvent A q i).indicator (factor A d q i) y ∂A.prefixModel.M T) := by
    rw [← integral_map (A.prefixModel.measurable_D a).aemeasurable hmap, hm,
      integral_smul_measure, ← integral_indicator hE]
    rw [← prefix_integral_shift A T (i : ℤ) (E.indicator F)]
    have hp (y : PositiveRecord k) : (E.indicator F) (shiftAt A (i : ℤ) y) =
        (rowEvent A q i).indicator (factor A d q i) y := by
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
      (projectedProduct A d)) x ∂A.prefixModel.M t) =
      (((1 / 4 : ℝ) / t.val : ℝ) : ℂ) * γ := by
    have hs : MeasurableSet (A.prefixModel.toPrefixData.cutoffEvent originalCutoff) :=
      A.prefixModel.measurable_u measurableSet_Iic
    rw [integral_indicator hs]
    have he := AffineReplace.projected_correlation A d γ hγ
    change (∫ y, projectedProduct A d y ∂A.prefixModel.M originalCutoff) = γ at he
    rw [ht, integral_smul_measure, ENNReal.toReal_ofReal (div_pos t.property originalCutoff.property).le,
      Complex.real_smul] at he
    rw [← he]
    push_cast
    rw [← mul_assoc]
    have htn : (t.val : ℂ) ≠ 0 := by exact_mod_cast t.property.ne'
    field_simp
  have hval : (∫ x, F (A.prefixModel.D a x) ∂A.prefixModel.M t) =
      (((1 / 4 : ℝ) / t.val : ℝ) : ℂ) * γ :=
    (integral_congr_ae (factor_after_dilation A d P q i hc)).trans hcut
  -- Divide out the phase mass normalization using the positive prime.
  have hqn : (q.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  apply mul_left_cancel₀ hqn
  rw [← hi, hval]
  change (((1 / 4 : ℝ) / ((P.val : ℝ) / (2 * (q.val : ℝ))) : ℝ) : ℂ) * γ = _
  push_cast
  have hPn : (P.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.property.ne'
  field_simp
  ring

theorem recover_correlation : AffineRecoverSpec.recoverCorrelationStatement := by
  intro k v Aux _ A d P J ν _ q hq hc γ hγ
  classical
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  letI : NeZero (P * J).val := ⟨(P * J).property.ne'⟩
  let T := cutoff P
  letI := A.prefixModel.probability T
  let L := (P * J).val
  let f (i : Fin L) := (rowEvent A q i.val).indicator (factor A d q i.val)
  have he (x : Sample k Aux) :
      rowMean ℂ P J q (A.prefixModel.z x.1) (fun i => factor A d q i.val x.1) =
        ((q.val : ℂ) / (L : ℂ)) * ∑ i : Fin L, f i x.1 := by
    unfold rowMean CodingRowsSpec.rowAverage CodingRowsSpec.rowIndices
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : x.1 ∈ rowEvent A q i.val
    · rw [ite_eq_left ((mem_rowEvent A q i.val x.1).mp hm), show f i x.1 = _ from indicator_of_mem hm _]
    · rw [ite_eq_right (mt (mem_rowEvent A q i.val x.1).mpr hm),
        show f i x.1 = _ from indicator_of_notMem hm _]
  change (∫ x, rowMean ℂ P J q (A.prefixModel.z x.1)
    (fun i => factor A d q i.val x.1) ∂law A P ν) = _
  simp_rw [he]
  rw [integral_const_mul]
  change _ * (∫ x, (∑ i : Fin L, f i x.1) ∂(A.prefixModel.M T).prod ν) = _
  rw [integral_fun_fst (μ := A.prefixModel.M T) (ν := ν) (fun y => ∑ i : Fin L, f i y),
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [integral_finsetSum _ (fun i _ => site_integrable A d P q i.val)]
  have hq' : q.val ≤ 2 * P.val := by
    have h : q.val ∈ Finset.Ioc P.val (2 * P.val) := Finset.mem_subtype.mp hq
    exact (Finset.mem_Ioc.mp h).2
  simp_rw [show ∀ i : Fin L, (∫ y, f i y ∂A.prefixModel.M T) =
    (1 / (2 * (P.val : ℂ))) * γ from fun i => site_integral A d P q i.val hq' hc γ hγ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P * J).property.ne'
  field_simp

end

end OrdinaryV89.AffineRecover
