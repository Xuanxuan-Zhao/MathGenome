import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HProductTripod
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HChangeOrigin
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HBoundary

/-! The ray boundary and proper compactification of a proper hyperbolic space. -/

namespace Geo05

/-- The ray and sequence boundaries agree, and the pointed compactification
and its convergence criterion are compatible with canonical changes of origin. -/
theorem rayBoundaryCompactification : HBoundarySpec.rayBoundaryCompactification := by
  intro X _ _ _ hX
  obtain ⟨hG, δ, hδ⟩ := hX
  have hτ := uniformTripodFiberBound_of_uniformlySlim hG δ hδ
  have hκ := productInequality_of_uniformTripodFiberBound hG hτ
  refine ⟨6 * δ, 6 * δ, hτ, hκ, ?_, ?_⟩
  · intro o
    refine ⟨?_, EndpointSpace.endpoint_isQuotientMap hG,
      EndpointSpace.compactHausdorffMetrizable o hG hτ, EndpointSpace.ofPoint_isOpenEmbedding hG hτ,
      EndpointSpace.ofPoint_denseRange o, tendsto_sampleGromovProduct o,
      EndpointSpace.tendsto_boundary_iff_product hG hτ⟩
    refine ⟨Equiv.ofBijective _ (RayBoundary.toSequenceBoundary_bijective hG (hκ o)), ?_⟩
    intro r a
    change RayBoundary.toSequenceBoundary (hκ o) (RayBoundary.ofRay r) =
      SequenceBoundary.ofSequence a ↔ _
    rw [RayBoundary.toSequenceBoundary_ofRay, SequenceBoundary.ofSequence_eq_iff (hκ o)]
    rfl
  · intro o p
    obtain ⟨e, f, he, hf, hr⟩ :=
      EndpointSpace.exists_changeOrigin hG (hκ o) (hκ p) hτ
    exact ⟨e, f, he, hf, fun r s => (hr r s).1,
      fun g hg => EndpointSpace.changeOrigin_unique hG hτ g e hg he⟩

end Geo05
