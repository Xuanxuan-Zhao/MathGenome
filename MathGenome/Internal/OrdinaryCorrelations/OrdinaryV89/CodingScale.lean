import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingScale

open CodingModelSpec CodingRawSpec CodingObservableSpec CodingScaleSpec

noncomputable section

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {c : ℝ} (hc : 0 < c)

private theorem map_uniformPrefix (t : Cutoff) :
    Measure.map (fun x : ℝ => x / c) (uniformPrefix (scaledCutoff c hc t)) =
      uniformPrefix t := by
  have hf : Measurable (fun x : ℝ => x / c) := measurable_id.div_const c
  have hpre : (fun x : ℝ => x / c) ⁻¹' Ioc 0 t.val = Ioc 0 (c * t.val) := by
    ext x
    change (0 < x / c ∧ x / c ≤ t.val) ↔ (0 < x ∧ x ≤ c * t.val)
    rw [lt_div_iff₀ hc, div_le_iff₀ hc, zero_mul, mul_comm t.val c]
  have hvolume : Measure.map (fun x : ℝ => x / c) volume = ENNReal.ofReal c • volume := by
    simpa only [div_eq_mul_inv, inv_inv, abs_of_pos hc] using
      Real.map_volume_mul_right (inv_ne_zero hc.ne')
  simp only [uniformPrefix, ProbabilityTheory.cond, scaledCutoff, Real.volume_Ioc, sub_zero]
  rw [Measure.map_smul _ hf.aemeasurable, ← hpre, ← Measure.restrict_map hf measurableSet_Ioc,
    hvolume, Measure.restrict_smul, smul_smul]
  rw [← ENNReal.ofReal_inv_of_pos (mul_pos hc t.property),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hc t.property).le),
    ← ENNReal.ofReal_inv_of_pos t.property]
  congr 2
  field_simp

private def rescaledData (P : PrefixData Ω) : PrefixData Ω where
  u x := P.u x / c
  measurable_u := P.measurable_u.div_const _
  M t := P.M (scaledCutoff c hc t)
  probability t := P.probability _
  joint_law t := by
    let := ProfiniteInt.haar_probability
    let f : ℝ → ℝ := fun x => x / c
    have hf : Measurable f := measurable_id.div_const c
    change Measure.map (Prod.map f id ∘ fun x => (P.u x, P.z x)) _ = _
    rw [← Measure.map_map (hf.prodMap measurable_id) (P.measurable_u.prodMk P.measurable_z),
      P.joint_law, ← Measure.map_prod_map _ _ hf measurable_id,
      Measure.map_id, map_uniformPrefix hc]
  consistency s t hst := by
    have hset : {x | P.u x / c ≤ s.val} = {x | P.u x ≤ (scaledCutoff c hc s).val} := by
      ext x
      simpa only [mem_ofPred_eq, scaledCutoff, mul_comm c s.val] using
        (div_le_iff₀ hc : P.u x / c ≤ s.val ↔ P.u x ≤ s.val * c)
    rw [hset]
    exact P.consistency _ _ (mul_lt_mul_of_pos_left hst hc)
  shift_preserves t := P.shift_preserves _
  shift_u x := by rw [P.shift_u]
  dilate_u a x := by rw [P.dilate_u, mul_div_assoc]
  __ := P

private theorem cutoffEvent_rescaled (P : PrefixData Ω) (t : Cutoff) :
    (rescaledData hc P).cutoffEvent t = P.cutoffEvent (scaledCutoff c hc t) := by
  ext x
  change P.u x / c ≤ t.val ↔ P.u x ≤ c * t.val
  rw [div_le_iff₀ hc, mul_comm t.val c]

private theorem raw_rescaled (P : PrefixData Ω) :
    raw (rescaledData hc P) = ENNReal.ofReal c⁻¹ • raw P := by
  symm
  apply (CodingRaw.uniqueRaw (rescaledData hc P)).2
  intro t
  rw [Measure.restrict_smul, cutoffEvent_rescaled hc, CodingRaw.restrictRaw, smul_smul]
  change (ENNReal.ofReal c⁻¹ * ENNReal.ofReal (c * t.val)) • P.M (scaledCutoff c hc t) =
    ENNReal.ofReal t.val • P.M (scaledCutoff c hc t)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private theorem reference_ac (P : PrefixData Ω) :
    (rescaledData hc P).reference ≪ P.reference ∧
      P.reference ≪ (rescaledData hc P).reference := by
  have hP := CodingRaw.nullEquivalence P
  have hQ := CodingRaw.nullEquivalence (rescaledData hc P)
  rw [raw_rescaled hc] at hQ
  exact ⟨hQ.2.trans (Measure.smul_absolutelyContinuous.trans hP.1),
    hP.2.trans ((Measure.absolutelyContinuous_smul
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hc))).trans hQ.1)⟩

private theorem reference_ae (P : PrefixData Ω) :
    ae (rescaledData hc P).reference = ae P.reference :=
  le_antisymm (reference_ac hc P).1.ae_le (reference_ac hc P).2.ae_le

private theorem scaleCutoff_comm (a : ℕ+) (t : Cutoff) :
    scaleCutoff a (scaledCutoff c hc t) = scaledCutoff c hc (scaleCutoff a t) :=
  Subtype.ext (mul_left_comm _ _ _)

private def rescaledModel (P : PrefixModel Ω) : PrefixModel Ω where
  toPrefixData := rescaledData hc P.toPrefixData
  dilationInverse a :=
    { R := (P.dilationInverse a).R
      measurable_R := (P.dilationInverse a).measurable_R
      left_inverse := (reference_ac hc P.toPrefixData).1.ae_le (P.dilationInverse a).left_inverse
      right_inverse := ((reference_ac hc P.toPrefixData).1.restrict _).ae_le
        (P.dilationInverse a).right_inverse }
  dilation_law a t := by
    change Measure.map (P.D a) (P.M (scaledCutoff c hc t)) =
      cond (P.M (scaledCutoff c hc (scaleCutoff a t))) (P.toPrefixData.phase a)
    rw [← scaleCutoff_comm hc]
    exact P.dilation_law a _

private def rescaledObservable {P : PrefixModel Ω} (O : Observable P) :
    Observable (rescaledModel hc P) where
  V := O.V
  measurable_V := by
    intro s hs
    change NullMeasurableSet (O.V ⁻¹' s) (rescaledData hc P.toPrefixData).reference
    simpa only [nullMeasurableSet_iff_eventuallyMeasurableSet, reference_ae hc] using
      (O.measurable_V hs : NullMeasurableSet (O.V ⁻¹' s) P.toPrefixData.reference)
  finite_range := O.finite_range
  abs_le_one := O.abs_le_one
  χ := O.χ
  sign := O.sign
  dilate a := (reference_ac hc P.toPrefixData).1.ae_le (O.dilate a)

theorem rescale : rescaleStatement := by
  intro Ω _ P c hc
  let Q := rescaledModel hc P
  have hae : ae Q.toPrefixData.reference = ae P.toPrefixData.reference :=
    reference_ae hc P.toPrefixData
  have hinv : Q.toPrefixData.invariant = P.toPrefixData.invariant := by
    ext s
    change (NullMeasurableSet s Q.toPrefixData.reference ∧
      ((P.S : Ω → Ω) ⁻¹' s) =ᵐ[Q.toPrefixData.reference] s) ↔
      (NullMeasurableSet s P.toPrefixData.reference ∧
        ((P.S : Ω → Ω) ⁻¹' s) =ᵐ[P.toPrefixData.reference] s)
    simp only [nullMeasurableSet_iff_eventuallyMeasurableSet, hae]
  refine ⟨Q, ?_, ?_⟩
  · exact {
      prefix_law := fun _ => rfl
      coordinate := rfl
      residue := rfl
      shift := rfl
      dilation := rfl
      phase := fun _ => rfl
      inverse_map := fun _ => rfl
      raw_measure := raw_rescaled hc _
      ae_reference := hae
      completed := by
        ext s
        change NullMeasurableSet s Q.toPrefixData.reference ↔
          NullMeasurableSet s P.toPrefixData.reference
        simp only [nullMeasurableSet_iff_eventuallyMeasurableSet, hae]
      invariant := hinv
      low_prime := fun R => by
        unfold PrefixData.lowPrimeInformation
        rw [hinv]
        rfl
      observable := fun O => ⟨rescaledObservable hc O, rfl, rfl, fun _ => rfl, fun _ => rfl⟩ }
  · change P.M (scaledCutoff c hc (integerCutoff 0)) = P.M ⟨c, hc⟩
    congr 1
    apply Subtype.ext
    simp [scaledCutoff, integerCutoff]

end
end OrdinaryV89.CodingScale
