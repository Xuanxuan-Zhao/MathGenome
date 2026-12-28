import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellularApproximation

open Set P202.Cellular
universe u v

namespace JointTopology.HCellApproxSpec

/-- TOP-04, relative cellular approximation. The indices refer to the ambient
CW structures, with the subcomplex filtered by intersection. -/
def relativeCellularApproximation : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (A : Subcomplex X) (f : C(X, Y)),
    (∀ n : ℕ, MapsTo f (A.carrier ∩ skeleton X (n : ℤ)) (skeleton Y (n : ℤ))) →
    ∃ g : C(X, Y), (∀ n : ℕ, MapsTo g (skeleton X (n : ℤ)) (skeleton Y (n : ℤ))) ∧
      Nonempty (f.HomotopyRel g A.carrier)

/-- The boundary can be arbitrary in the n-skeleton, including for j = 0. -/
def diskIntoSkeleton : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (n j : ℕ), j ≤ n →
    ∀ f : C(Disk j, X), (∀ z : Sphere j, f (boundaryInclusion j z) ∈ skeleton X n) →
    ∃ g : C(Disk j, X), range g ⊆ skeleton X n ∧
      Nonempty (f.HomotopyRel g (range (boundaryInclusion j)))

/-- Relative n-skeleton of an ordinary CW pair. If A already contains the
n-skeleton, this compresses every relative j-disk into A, fixing its boundary. -/
def diskIntoRelativeSkeleton : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] (A : Set X), CWSpec.pair X A →
    ∀ (n j : ℕ), j ≤ n → ∀ f : C(Disk j, X),
    (∀ z : Sphere j, f (boundaryInclusion j z) ∈ A ∪ skeleton X n) →
    ∃ g : C(Disk j, X), range g ⊆ A ∪ skeleton X n ∧
      Nonempty (f.HomotopyRel g (range (boundaryInclusion j)))

end JointTopology.HCellApproxSpec
