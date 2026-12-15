import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KPathSpace
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KEndpointCharts
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KRadialCover
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalTopology
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KEndpointHomeo
import Mathlib.Topology.Homotopy.Lifting

/-! The endpoint homeomorphism for the simply connected case of Cartan–Hadamard. -/

namespace Geo05.KEndpointHomeo

universe u

/-- Evaluation at the final parameter gives a homeomorphism from based local
geodesics in a simply connected complete locally CAT(0) length space. -/
theorem endpointHomeomorph : EndpointHomeoSpec.endpointHomeomorph.{u} := by
  intro X _ _ _ hX hcat o
  let e : LocalGeodesic o → X := LocalGeodesic.endpoint
  let c₀ : LocalGeodesic o := LocalGeodesic.constant o
  have : CompleteSpace (LocalGeodesic o) := KPathSpace.completeSpace hX hcat o
  have : PathConnectedSpace (LocalGeodesic o) := KPathSpace.pathConnectedSpace o
  have : LocallyPathConnectedSpace X := KLocalTopology.locallyPathConnectedSpace hX hcat
  have he : IsBallLocalIsometry e := by
    intro c
    obtain ⟨r, hr, _, hchart⟩ := KEndpointCharts.existsEndpointCharts hX hcat c
    refine ⟨r, hr, isometry_iff_dist_eq.mpr ?_, hchart.1.surjOn⟩
    intro a b
    exact (hchart.2 a a.property b b.property).symm
  have hcover : IsCoveringMap e := he.isCoveringMap hX hcat
  obtain ⟨s, ⟨hs₀, hs⟩, _⟩ :=
    hcover.existsUnique_continuousMap_lifts (ContinuousMap.id X) o c₀ rfl
  have hright : Function.RightInverse s e := fun y => congrFun hs y
  have hleft : Function.LeftInverse s e := by
    -- The composite and the identity lift the same map and agree at the constant path.
    have hcomp : e ∘ (s ∘ e) = e ∘ id := funext fun c => hright (e c)
    have hagree : (s ∘ e) c₀ = id c₀ := hs₀
    exact congrFun (hcover.eq_of_comp_eq
      (s.continuous.comp hcover.continuous) continuous_id hcomp c₀ hagree)
  exact ⟨{
    toFun := e
    invFun := s
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcover.continuous
    continuous_invFun := s.continuous }, fun _ => rfl⟩

end Geo05.KEndpointHomeo
