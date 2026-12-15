import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLocalTopology
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KUniversal
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringClassification

/-! The topological universal cover of a connected locally CAT(0) length space. -/

set_option autoImplicit false

namespace Geo05.KUniversal

open P202Specs.Topology

universe u v

/-- The trivial-subgroup endpoint projection is a simply connected cover with
unique based lifts to connected pointed covers of the base. -/
theorem universalCover : KUniversalSpec.universalCover.{u,v} := by
  intro Y _ _ hlength hcat y
  have : LocallyPathConnectedSpace Y := KLocalTopology.locallyPathConnectedSpace hlength hcat
  have : PathConnectedSpace Y := KLocalTopology.pathConnectedSpace hlength hcat
  have hsemi := KLocalTopology.semilocallySimplyConnected hlength hcat
  obtain ⟨hcover, hsimply, hlift⟩ :=
    P202.Topology.CoveringClassification.universalCover.{u,v} Y hsemi y
  obtain ⟨hprojection, hsurjective⟩ := (P202.Topology.coveringBridge _ _ _).mp hcover
  refine ⟨hprojection, hsurjective, rfl, hsimply, ?_⟩
  intro E _ _ e p hp hsurj
  exact hlift E e p ((P202.Topology.coveringBridge E Y p.map).mpr ⟨hp, hsurj⟩)

end Geo05.KUniversal
