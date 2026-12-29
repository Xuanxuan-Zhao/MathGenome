import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInverseMaps
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C03_06

open MeasureTheory
namespace A056.OT

private theorem swap_optimal {X : Type*} [MeasurableSpace X]
    {c : X × X → EReal} (hc : Measurable c) (hs : c ∘ Prod.swap = c)
    {μ ν : ProbabilityMeasure X} {π : ProbabilityMeasure (X × X)}
    (hp : IsOptimalPlan c μ ν π) : IsOptimalPlan c ν μ (π.map Prod.swap) := by
  have flipPlan : ∀ {α β : ProbabilityMeasure X} {ρ : ProbabilityMeasure (X × X)},
      ρ ∈ couplings α β → ρ.map Prod.swap ∈ couplings β α ∧
        planCost c (ρ.map Prod.swap) = planCost c ρ := by
    intro α β ρ hr
    constructor
    · obtain ⟨h₁, h₂⟩ := mem_couplings_iff.mp hr
      apply mem_couplings_iff.mpr
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst measurable_swap,
        Measure.map_map measurable_snd measurable_swap]
      exact ⟨h₂, h₁⟩
    · unfold planCost
      rw [ProbabilityMeasure.toMeasure_map,
        A056.OT.integral_map measurable_swap.aemeasurable hc.aemeasurable, hs]
  obtain ⟨hm, he⟩ := flipPlan hp.1
  refine ⟨hm, le_antisymm ?_ (iInf₂_le _ hm)⟩
  rw [he, hp.2]
  refine le_iInf₂ fun ρ hr => ?_
  obtain ⟨hr', he'⟩ := flipPlan hr
  rw [← he']
  exact iInf₂_le _ hr'

private theorem left_inverse_of_swap {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {μ ν : ProbabilityMeasure X} {T R : X → X} (ht : Measurable T) (hr : Measurable R)
    (he : (graphLaw μ T ht).map Prod.swap = graphLaw ν R hr) :
    ∀ᵐ x ∂(μ : Measure X), R (T x) = x := by
  have hg : ∀ᵐ z ∂((graphLaw μ T ht).map Prod.swap : Measure (X × X)), z.2 = R z.1 := by
    rw [he, graphLaw, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk hr).aemeasurable
      (measurableSet_eq_fun measurable_snd (hr.comp measurable_fst))).2
        (Filter.Eventually.of_forall fun _ => rfl)
  rw [graphLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at hg
  have h := ae_of_ae_map (measurable_id.prodMk ht).aemeasurable
    (ae_of_ae_map measurable_swap.aemeasurable hg)
  exact h.mono fun _ hx => hx.symm

theorem brenier_inverse : Spec.brenier_inverse := by
  intro d μ ν hμ hν ha hb c T R hT hR
  have hc : Continuous c := continuous_coe_real_ereal.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)
  have hcost : IsCost c := ⟨hc.measurable, 0, fun z =>
    EReal.coe_le_coe_iff.mpr (div_nonneg (sq_nonneg _) (by norm_num))⟩
  have hs : c ∘ Prod.swap = c := by
    funext z
    simp only [Function.comp_apply, c, Prod.fst_swap, Prod.snd_swap, norm_sub_rev z.2 z.1]
  obtain ⟨u, hm, _⟩ := brenier hμ hν ha
  obtain ⟨v, hn, _⟩ := brenier hν hμ hb
  have ht : IsOptimalPlan c μ ν (graphLaw μ T hT.1.1) :=
    ⟨graphLaw_mem_couplings hT.1, (planCost_graphLaw hcost μ hT.1.1).trans (hT.2.trans hm)⟩
  have hr : IsOptimalPlan c ν μ (graphLaw ν R hR.1.1) :=
    ⟨graphLaw_mem_couplings hR.1, (planCost_graphLaw hcost ν hR.1.1).trans (hR.2.trans hn)⟩
  have e := v.unique (swap_optimal hc.measurable hs ht) hr
  have f := u.unique (swap_optimal hc.measurable hs hr) ht
  exact ⟨ht, hr, e, left_inverse_of_swap _ _ e, left_inverse_of_swap _ _ f⟩

end A056.OT
