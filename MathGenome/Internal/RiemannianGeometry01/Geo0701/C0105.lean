import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0105
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialNormalCoordinates

set_option autoImplicit false

namespace Geo0701.C0105

open Specs.Geo0701.C0105
open P202.Geometry

universe u

theorem spray_exists : spray_existsType.{u} :=
  GeodesicIVP.spray_exists

theorem family_exists : family_existsType.{u} :=
  ExponentialNormalCoordinates.family_exists

theorem maximal_exists : maximal_existsType.{u} := by
  intro n M _ S C w
  obtain ⟨F, hF⟩ := family_exists S C
  exact ⟨F.interval w, F.curve w, hF w⟩

theorem maximal_unique : maximal_uniqueType.{u} :=
  GeodesicIVP.maximal_unique

theorem domain_open_smooth : domain_open_smoothType.{u} :=
  GeodesicIVP.domain_open_smooth

theorem affine_geodesic : affine_geodesicType.{u} :=
  GeodesicIVP.affine_geodesic

theorem maximal_affine : maximal_affineType.{u} :=
  GeodesicIVP.maximal_affine

theorem zero_maximal : zero_maximalType.{u} :=
  GeodesicIVP.zero_maximal

theorem constant_speed : constant_speedType.{u} :=
  GeodesicIVP.constant_speed

end Geo0701.C0105
