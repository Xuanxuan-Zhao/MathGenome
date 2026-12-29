import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTValueLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPlanLimits
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC
import Mathlib.Topology.Order.LiminfLimsup

open MeasureTheory Filter Topology
namespace A056.OT

theorem kantorovich_le_liminf : Spec.kantorovich_le_liminf := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν a b c r hμ hν hc hr
  let v := fun n => kantorovich c (μ n) (ν n)
  obtain ⟨k, hv, hk⟩ := exists_seq_tendsto_liminf (f := atTop) (u := v)
  choose p hp using fun i => exists_optimalPlan (μ (k i)) (ν (k i)) hc hr
  obtain ⟨π, hπ, φ, hφ, hlim⟩ :=
    couplingSubseq (hμ.comp hk) (hν.comp hk) p (fun i => (hp i).1)
  have hcost : Tendsto (fun i => planCost c (p (φ i))) atTop (𝓝 (liminf v atTop)) :=
    (hv.comp hφ.tendsto_atTop).congr (fun i => (hp (φ i)).2.symm)
  calc
    kantorovich c a b ≤ planCost c π := iInf₂_le π hπ
    _ ≤ liminf (fun i => planCost c (p (φ i))) atTop := integral_le_liminf hlim hc hr
    _ = liminf v atTop := hcost.liminf_eq

end A056.OT
