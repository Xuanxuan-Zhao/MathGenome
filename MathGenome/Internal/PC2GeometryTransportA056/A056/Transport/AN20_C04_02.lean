import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWpNarrow
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTUniformTails
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTTailTransport

open Filter Topology
namespace A056.OT

theorem wassersteinTopology : Spec.wassersteinTopology := by
  unfold Spec.wassersteinTopology
  intro X _ _ _ _ _ _ p hp μ ν o transport narrow moments tail tails
  refine ⟨wpNarrow μ ν o, ?_, ?_⟩
  · rintro ⟨hn, hm⟩
    exact ⟨hn, uniformTails o μ ν hn hm⟩
  · rintro ⟨hn, hb, ht⟩
    apply tailTransport o μ ν hn
    intro η hη
    filter_upwards [ht.eventually (gt_mem_nhds hη)] with R hR
    intro j
    exact (le_ciSup (hb R) j).trans hR.le

end A056.OT
