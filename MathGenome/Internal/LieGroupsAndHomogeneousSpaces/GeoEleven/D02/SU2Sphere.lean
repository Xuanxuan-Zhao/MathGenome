import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SU2Sphere
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.QuaternionMatrices
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups

namespace GeoEleven.SU2Sphere

open Specs.GeoEleven.QuaternionMatrices Specs.GeoEleven.SU2Sphere

noncomputable def unitQuaternionSphere : unitQuaternionSphereType :=
  unitQuaternionSphereValue

theorem unitQuaternionSimplyConnected : unitQuaternionSimplyConnectedType := by
  have hSphere : SimplyConnectedSpace SphereThree :=
    (P202.Topology.spheresSimplyConnected 3 (by decide)).2
  exact unitQuaternionSphere.toHomotopyEquiv.simplyConnectedSpace_iff.mpr hSphere

theorem su2SimplyConnected : su2SimplyConnectedType := by
  obtain ⟨_, _, e, hForward, hInverse, _, _⟩ := QuaternionMatrices.unitQuaternionSU2
  let h : UnitQuaternion ≃ₜ SU₂ :=
    { toEquiv := e.toEquiv
      continuous_toFun := hForward.continuous
      continuous_invFun := hInverse.continuous }
  exact h.toHomotopyEquiv.simplyConnectedSpace_iff.mp unitQuaternionSimplyConnected

theorem su2Connected : su2ConnectedType := by
  let : SimplyConnectedSpace SU₂ := su2SimplyConnected
  exact inferInstanceAs (ConnectedSpace SU₂)

end GeoEleven.SU2Sphere
