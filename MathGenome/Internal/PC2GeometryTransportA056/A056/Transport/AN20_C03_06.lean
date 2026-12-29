import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C03_06
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGraphUniqueness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTBrenierGraph

open MeasureTheory
namespace A056.OT

theorem brenier : Spec.brenier := by
  intro d μ ν hμ hν hac c
  have hc : Continuous c := continuous_coe_real_ereal.comp
    (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)
  have hb : ∀ z, ((0 : ℝ) : EReal) ≤ c z := fun z =>
    EReal.coe_le_coe_iff.mpr (div_nonneg (sq_nonneg _) (by norm_num))
  obtain ⟨π, hp⟩ := exists_optimalPlan μ ν hc.lowerSemicontinuous hb
  have hf : kantorovich c μ ν ≠ ⊤ := by
    have hi := euclideanCouplingMoment (by norm_num : (1 : ℝ) ≤ 2) hμ hν hp.1
    simp only [Real.rpow_two] at hi
    rw [← hp.2, planCost]
    intro heq
    exact EReal.coe_ne_top _ ((integral_real (hi.div_const 2)).symm.trans heq)
  -- Every optimizer, including the average of two optimizers, is a graph.
  have hall : ∀ ρ, IsOptimalPlan c μ ν ρ → ∃ T : E d → E d, Measurable T ∧
      (ρ : Measure (E d × E d)) {z | z.2 = T z.1} = 1 := by
    intro ρ hr
    obtain ⟨_, _, _, _, _, _, _, T, hT, _, _, hg, _⟩ := brenierGraph hμ hν hac hr
    exact ⟨T, hT, (prob_compl_eq_zero_iff
      (measurableSet_eq_fun measurable_snd (hT.comp measurable_fst))).mp hg⟩
  obtain ⟨hu, hm, T, hT, ht, huniq⟩ := optimal_graph_uniqueness
    (c := c) ⟨hc.measurable, 0, hb⟩ hf ⟨π, hp⟩ hall
  obtain ⟨φ, hφ, hl, _, _, _, _, S, hS, _, hd, _, he, _⟩ := brenierGraph hμ hν hac ht
  refine ⟨hu, hm, T, hT, ht, huniq, φ, hφ, hl, ?_⟩
  filter_upwards [ae_eq_of_graphLaw_eq hT.1.1 hS he, hd] with x hx hdx
  exact ⟨hdx.1, hx.trans hdx.2.1⟩

end A056.OT
