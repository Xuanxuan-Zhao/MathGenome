import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTTwistContact
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTSingletonFibers
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGraphUniqueness

open MeasureTheory Set
namespace A056.OT

theorem compactTwist : Spec.compactTwist := by
  intro d m U X Y hX hY _ hU hsub c D hc hD hd ht μ ν hac
  letI : Nonempty X := μ.nonempty
  let k : X × Y → ℝ := fun z => c (z.1.val,z.2)
  let C : X × Y → EReal := fun z => k z
  have hk : Continuous k := hc.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun z => ⟨hsub z.1.property, trivial⟩)
  have hC : Continuous C := continuous_coe_real_ereal.comp hk
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty hk.continuousOn
  have hb : ∀ w, (k z : EReal) ≤ C w :=
    fun w => EReal.coe_le_coe_iff.mpr (hz (mem_univ w))
  have hex := exists_optimalPlan μ ν hC.lowerSemicontinuous hb
  have hfin : kantorovich C μ ν ≠ ⊤ := by
    obtain ⟨π, _, he⟩ := hex
    have hi : Integrable k (π : Measure (X × Y)) :=
      hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← he, planCost, show C = (fun w => (k w : EReal)) from rfl, integral_real hi]
    exact EReal.coe_ne_top _
  obtain ⟨f,g,F,_,_,_,_,_,hclosed,hfull,hu⟩ :=
    twistContact hU hsub c D hc hD hd ht μ ν hac
  have hall : ∀ π, IsOptimalPlan C μ ν π → ∃ T : X → Y, Measurable T ∧
      (π : Measure (X × Y)) {w | w.2 = T w.1} = 1 := by
    intro π hp
    obtain ⟨T,hT,he,_⟩ := graphLaw_of_singletonFibers
      (isCompact_iff_compactSpace.mpr hX) (isCompact_iff_compactSpace.mpr hY) hp.1
      hclosed ((prob_compl_eq_zero_iff hclosed.measurableSet).mp (hfull π hp))
      (hu.mono fun _ hx => hx.2)
    refine ⟨T,hT,?_⟩
    rw [he, graphLaw, ProbabilityMeasure.toMeasure_map]
    have hm : MeasurableSet {w : X × Y | w.2 = T w.1} :=
      measurableSet_eq_fun measurable_snd (hT.comp measurable_fst)
    apply (prob_compl_eq_zero_iff hm).mp
    exact (ae_map_iff (measurable_id.prodMk hT).aemeasurable hm).2
      (Filter.Eventually.of_forall fun _ => rfl)
  obtain ⟨⟨π,_,uniq⟩,_,T,hT,hopt,_⟩ :=
    optimal_graph_uniqueness ⟨hC.measurable, k z, hb⟩ hfin hex hall
  exact ⟨T,hT.1.1,hT.1,hopt,fun ρ hr => (uniq ρ hr).trans (uniq _ hopt).symm⟩

end A056.OT
