import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.OpenLoop

open Set

namespace Specs.YeChenExp.Uniformization

open Base (Sphere unitDisk)
open Geometry (PointedDiskCover sphereCharts planeCharts)
open OpenLoop (HasThreeOmissions)

/-- A connected open sphere domain omitting three points has a universal
holomorphic disk cover centered over any specified point of the domain. -/
def sphere_disk_cover_type : Prop :=
  ∀ {U : Set Sphere}, IsOpen U → IsConnected U → HasThreeOmissions U →
    ∀ x ∈ U, ∃ p : ℂ → Sphere, PointedDiskCover sphereCharts U x p

/-- The planar version for two distinct finite omissions, with regularity
of the projection in the finite coordinate. -/
def plane_disk_cover_type : Prop :=
  ∀ {U : Set ℂ}, D12Complex.IsDomain U →
    ∀ {a b : ℂ}, a ≠ b → a ∉ U → b ∉ U →
    ∀ x ∈ U, ∃ p : ℂ → ℂ, PointedDiskCover planeCharts U x p ∧
      ∀ z ∈ unitDisk, deriv p z ≠ 0

end Specs.YeChenExp.Uniformization
