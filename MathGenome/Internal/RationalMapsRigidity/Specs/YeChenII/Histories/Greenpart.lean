import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiGreenDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnGreen

open Set Filter
open scoped Topology

namespace YeChenII.GreenpartSpec

open DiskSpec (S sphericalDist)
open CoverdefsSpec (IsUniformlyThick coveringRadius)
open GreenSpec (HasSphereGreen sphereGreen)
open HiGreenSpec (greenRegularPart)

/-- The zero-extended Green kernel has a finite spherical regular part at
every pole, with uniformly bounded error relative to the log covering radius. -/
def uniformlyThick_greenRegularPart_type : Prop :=
  ∀ {𝒳 : Set (Set S)}, IsUniformlyThick 𝒳 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X ∈ 𝒳, ∀ z ∈ X,
      HasSphereGreen X z ∧
      (∀ y ∉ connectedComponentIn X z, sphereGreen X z y = 0) ∧
      Tendsto (fun y => sphereGreen X z y + Real.log (sphericalDist z y))
        (𝓝[≠] z) (𝓝 (greenRegularPart X z)) ∧
      |greenRegularPart X z - Real.log (coveringRadius X z)| ≤ K

end YeChenII.GreenpartSpec
