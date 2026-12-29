import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPlanLimits
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC

open MeasureTheory Filter Topology
namespace A056.OT

theorem couplings_nonempty_seqCompact : Spec.couplings_nonempty_seqCompact := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν
  exact ⟨⟨_, prod_mem_couplings μ ν⟩, seqCompactCouplings μ ν⟩

theorem exists_optimalPlan : Spec.exists_optimalPlan := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c b hc hb
  have hl : LowerSemicontinuous (planCost c) := by
    intro π t ht
    apply eventually_iff_seq_eventually.mpr
    intro p hp
    exact eventually_lt_of_lt_liminf (ht.trans_le (integral_le_liminf hp hc hb))
  obtain ⟨π, hπ, hm⟩ := LowerSemicontinuousOn.exists_isMinOn
    (couplings_nonempty_seqCompact μ ν).1 (compactCouplings μ ν) (hl.lowerSemicontinuousOn _)
  refine ⟨π, hπ, le_antisymm ?_ (iInf₂_le π hπ)⟩
  exact le_iInf₂ fun ρ hρ => (isMinOn_iff.mp hm) ρ hρ

theorem kantorovich_finite : Spec.kantorovich_finite := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c b hc hb hfin
  obtain ⟨ρ, hρ, hcost⟩ := hfin
  obtain ⟨π, _, heq⟩ := exists_optimalPlan μ ν hc hb
  constructor
  · rw [← heq, planCost, (integral_shift hc.measurable hb).2, EReal.bot_lt_add_iff]
    exact ⟨EReal.bot_lt_coe_ennreal _, EReal.bot_lt_coe _⟩
  · exact lt_of_le_of_lt (iInf₂_le ρ hρ) hcost

theorem optimalPlan_of_kantorovich_top : Spec.optimalPlan_of_kantorovich_top := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c h π hπ
  exact ⟨hπ, le_antisymm (by rw [h]; exact le_top) (iInf₂_le π hπ)⟩

end A056.OT
