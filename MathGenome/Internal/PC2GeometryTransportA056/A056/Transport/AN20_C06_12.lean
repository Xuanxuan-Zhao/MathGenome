import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_12
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_11
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEVILimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEnergyIdentity

open MeasureTheory Set Filter A056.Transport
open scoped Topology
namespace A056.OT.Heat

private lemma rightTrace {Z : Type} [MetricSpace Z] {m : ℝ → Z} (h : AC m 0 1) :
    Tendsto m (𝓝[≥] 0) (𝓝 (m 0)) := by
  obtain ⟨g, hg, _, bound⟩ := h
  have gi : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (hg.integrable le_rfl)
  have hc := intervalIntegral.continuousOn_primitive_interval' gi left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  have ht := (hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto
  rw [intervalIntegral.integral_same] at ht
  have sub : 𝓝[≥] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsGE zero_lt_one))
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (ht.mono_left sub)
  filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1 from zero_lt_one)] with t ht'
  rw [dist_comm]
  exact bound 0 (left_mem_Icc.mpr zero_le_one) t ht' ht'.1

theorem heatEVI : HeatSpec.heatEVI := by
  intro n κ hk μ
  let m : ℝ → Pp (E n) 2 one_le_two := fun t => ⟨_, OUCoupling.flowMoment κ t μ⟩
  have law : ∀ t, 0 ≤ t → (m t).law = ouFlow κ t μ.law := fun _ _ => rfl
  have init : m 0 = μ := Subtype.ext (solution hk μ).1.2.2.1
  obtain ⟨evi, ac, fin, _⟩ := Mixture.limitEVI hk μ m law (d := Pp.metricSpace) rfl
  refine ⟨Pp.metricSpace, rfl, m, law, init, ?_, ac, evi, fin⟩
  have tr := rightTrace (ac 0 1 le_rfl zero_le_one)
  rwa [init] at tr

theorem classicalIdentity : HeatSpec.classicalIdentity := by
  intro n μ hb κ t hk ht
  have hr := (Mixture.regular μ hb hk).2 t ht
  exact ⟨hr.1, fun x => (hr.2 x).1, Mixture.energyIdentity μ hb hk ht⟩

end A056.OT.Heat
