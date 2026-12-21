import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.QuaternionMatrices
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped Quaternion

namespace Specs.GeoEleven.SU2Sphere

open QuaternionMatrices

abbrev SphereThree := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

abbrev unitQuaternionSphereType : Type := UnitQuaternion ≃ₜ SphereThree

/-- The homeomorphism taking a unit quaternion to its four real coordinates. -/
noncomputable def unitQuaternionSphereValue : unitQuaternionSphereType :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype (fun q => by
    change q ∈ Metric.sphere (0 : ℍ) 1 ↔
      Quaternion.linearIsometryEquivTuple q ∈ SphereThree
    rw [Metric.mem_sphere, Metric.mem_sphere, dist_zero_right, dist_zero_right,
      Quaternion.linearIsometryEquivTuple.norm_map])

def unitQuaternionSimplyConnectedType : Prop := SimplyConnectedSpace UnitQuaternion

def su2SimplyConnectedType : Prop := SimplyConnectedSpace SU₂

def su2ConnectedType : Prop := ConnectedSpace SU₂

end Specs.GeoEleven.SU2Sphere
