import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C05_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInteractionCorrection
import Batteries.Tactic.OpenPrivate

open MeasureTheory
namespace A056.OT

open private liftMoment integrateCorrection from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInteractionCorrection

variable {d : ℕ}

private theorem potentialUnderPlan {V : E d → ℝ} (hv : Continuous V)
    {C : ℝ} (hg : ∀ x, |V x| ≤ C * (1 + ‖x‖ ^ 2))
    (ρ : Pp (E d) 2 (by norm_num)) (π : ProbabilityMeasure (E d × E d))
    {f : E d × E d → E d} (hf : Measurable f) (he : π.map f = ρ.law) :
    Integrable (fun z => V (f z)) (π : Measure _) ∧
    potentialIntegral V ρ.law = ↑(∫ z, V (f z) ∂(π : Measure _)) := by
  have h := (liftMoment ρ π hf he).1
  have hi : Integrable (fun z => V (f z)) (π : Measure _) := by
    refine Integrable.mono' (((integrable_const (1 : ℝ)).add h.norm.integrable_sq).const_mul C)
      (hv.comp_aestronglyMeasurable h.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hg _
  refine ⟨hi, ?_⟩
  rw [potentialIntegral, ← he, ProbabilityMeasure.toMeasure_map,
    OT.integral_map (f := fun x => (V x : EReal)) hf.aemeasurable
      (continuous_coe_real_ereal.comp hv).aemeasurable]
  exact integral_real hi

theorem barycenterGeodesic : Spec.barycenterGeodesic := by
  intro d _ μ ν γ hγ t
  obtain ⟨π,h,e⟩ := displacementOfGeodesic (by norm_num) μ ν γ hγ
  obtain ⟨hx, ex⟩ := liftMoment μ π measurable_fst h.1.1
  obtain ⟨hy, ey⟩ := liftMoment ν π measurable_snd h.1.2
  have hm : Measurable (interpolatePoint (d := d) (t : ℝ)) := by
    unfold interpolatePoint
    fun_prop
  rw [← (liftMoment (γ t) π hm (e t).symm).2]
  unfold interpolatePoint
  have ix : Integrable (fun z : E d × E d => (1 - (t : ℝ)) • z.1) (π : Measure _) :=
    (hx.const_smul (1 - (t : ℝ))).integrable (by norm_num)
  have iy : Integrable (fun z : E d × E d => (t : ℝ) • z.2) (π : Measure _) :=
    (hy.const_smul (t : ℝ)).integrable (by norm_num)
  rw [MeasureTheory.integral_add ix iy, integral_smul, integral_smul, ex, ey]

theorem potentialKConvex : Spec.potentialKConvex := by
  rintro d _ V K hv ⟨C,hg⟩ hc μ ν γ hγ
  refine ⟨hγ, by rw [hγ.1], by rw [hγ.2.1], ?_⟩
  intro t _ _
  obtain ⟨π,h,e⟩ := displacementOfGeodesic (by norm_num) μ ν γ hγ
  have hm : Measurable (interpolatePoint (d := d) (t : ℝ)) := by
    unfold interpolatePoint
    fun_prop
  obtain ⟨hx,ex⟩ := potentialUnderPlan hv hg μ π measurable_fst h.1.1
  obtain ⟨hy,ey⟩ := potentialUnderPlan hv hg ν π measurable_snd h.1.2
  obtain ⟨hz,ez⟩ := potentialUnderPlan hv hg (γ t) π hm (e t).symm
  have hd : MemLp (fun z : E d × E d => z.1 - z.2) 2 (π : Measure _) :=
    (liftMoment μ π measurable_fst h.1.1).1.sub (liftMoment ν π measurable_snd h.1.2).1
  have hi := integrateCorrection (1 - (t : ℝ)) (t : ℝ) (K / 2 * (t : ℝ) * (1 - (t : ℝ)))
    hx hy hd.norm.integrable_sq hz (fun z => potentialChord V K hc z.1 z.2 t t.property)
  have hs := EReal.coe_injective ((planCost_power (μ := μ) (ν := ν) h.1).symm.trans
    (h.2.trans (wp_rpow μ ν).symm))
  simp only [Real.rpow_two, dist_eq_norm] at hs
  rw [hs] at hi
  dsimp only
  rw [ez, ex, ey, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  exact EReal.coe_le_coe_iff.mpr hi

theorem interactionGeodesic : Spec.interactionGeodesic := by
  intro d _ W L hw he hg hc μ ν γ hγ t
  obtain ⟨π,h,e⟩ := displacementOfGeodesic (by norm_num) μ ν γ hγ
  rw [e t]
  exact interactionCorrection W L hw he hg hc μ ν π h t

theorem interactionConvex : Spec.interactionConvex := by
  intro d hd W hw he hg hc μ ν γ hγ
  refine ⟨hγ, by rw [hγ.1], by rw [hγ.2.1], ?_⟩
  intro t _ _
  have hi := interactionGeodesic hd W 0 hw he hg (by simpa using hc) μ ν γ hγ t
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  apply EReal.coe_le_coe_iff.mpr
  simpa using hi

theorem interactionFixedBarycenter : Spec.interactionFixedBarycenter := by
  intro d hd W L hw he hg hc _ μ ν γ hγ hb
  constructor
  · intro t
    rw [barycenterGeodesic hd μ ν γ hγ t, hb, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨hγ, by rw [hγ.1], by rw [hγ.2.1], ?_⟩
  intro t _ _
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]
  apply EReal.coe_le_coe_iff.mpr
  simpa [hb] using interactionGeodesic hd W L hw he hg hc μ ν γ hγ t

end A056.OT
