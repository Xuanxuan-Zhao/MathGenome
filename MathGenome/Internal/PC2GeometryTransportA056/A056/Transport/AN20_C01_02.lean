import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_01

open MeasureTheory
open scoped ENNReal
namespace A056.OT

theorem couplings_convex : Spec.couplings_convex := by
  intro X Y _ _ μ ν π ρ hp hr a b hab
  have hprob : IsProbabilityMeasure
      (a • (π : Measure (X × Y)) + b • (ρ : Measure (X × Y))) := by
    constructor
    simp [Measure.add_apply, Measure.smul_apply, hab]
  refine ⟨⟨_, hprob⟩, mem_couplings_iff.mpr ?_, rfl⟩
  obtain ⟨px, py⟩ := mem_couplings_iff.mp hp
  obtain ⟨rx, ry⟩ := mem_couplings_iff.mp hr
  let m := a • (π : Measure (X × Y)) + b • (ρ : Measure (X × Y))
  change m.map Prod.fst = _ ∧ m.map Prod.snd = _
  unfold m
  constructor
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable, px, rx, ← add_smul, hab, one_smul]
  · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable, py, ry, ← add_smul, hab, one_smul]

theorem prod_mem_couplings : Spec.prod_mem_couplings := by
  intro X Y _ _ μ ν
  apply mem_couplings_iff.mpr
  let m := (μ : Measure X).prod (ν : Measure Y)
  change m.map Prod.fst = _ ∧ m.map Prod.snd = _
  simp [m]

theorem graphLaw_mem_couplings : Spec.graphLaw_mem_couplings := by
  intro X Y _ _ μ ν T hT
  have hg : Measurable (fun x => (x, T x)) := measurable_id.prodMk hT.1
  apply mem_couplings_iff.mpr
  simp only [graphLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hg,
    Measure.map_map measurable_snd hg]
  exact ⟨Measure.map_id, congrArg (fun p : ProbabilityMeasure Y => (p : Measure Y)) hT.2⟩

theorem planCost_graphLaw : Spec.planCost_graphLaw := by
  intro X Y _ _ c hc μ T hT
  obtain ⟨b, hb⟩ := hc.2
  have hg : Measurable (fun x => (x, T x)) := measurable_id.prodMk hT
  exact (pushforward_extended μ hg hc.1 hb).2.2

theorem kantorovich_le_monge : Spec.kantorovich_le_monge := by
  intro X Y _ _ c hc μ ν
  unfold monge
  refine le_iInf fun T => le_iInf fun hT => ?_
  rw [← planCost_graphLaw hc μ hT.1]
  unfold kantorovich
  exact iInf₂_le (graphLaw μ T hT.1) (graphLaw_mem_couplings hT)

theorem eq_graphLaw_of_full_mass : Spec.eq_graphLaw_of_full_mass := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν π T hT hp hfull
  have hs : MeasurableSet {z : X × Y | z.2 = T z.1} :=
    measurableSet_eq_fun measurable_snd (hT.comp measurable_fst)
  have he : ∀ᵐ z ∂(π : Measure (X × Y)), z.2 = T z.1 :=
    (prob_compl_eq_zero_iff hs).mpr hfull
  have hg : Measurable (fun x => (x, T x)) := measurable_id.prodMk hT
  obtain ⟨hx, hy⟩ := mem_couplings_iff.mp hp
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    rw [graphLaw, ProbabilityMeasure.toMeasure_map, ← hx, Measure.map_map hg measurable_fst]
    have hid : id =ᵐ[(π : Measure (X × Y))] (fun x => (x, T x)) ∘ Prod.fst :=
      he.mono fun z hz => Prod.ext rfl hz
    exact Measure.map_id.symm.trans (Measure.map_congr hid)
  · refine ⟨hT, ProbabilityMeasure.toMeasure_injective ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, ← hx, Measure.map_map hT measurable_fst, ← hy]
    exact Measure.map_congr (Filter.EventuallyEq.symm he)

end A056.OT
