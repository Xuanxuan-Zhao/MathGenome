import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal
import Mathlib.Topology.PartitionOfUnity

namespace JointTopology.Bundles
open Specs.Geo0702.Core.Principal
universe u v
variable {X : Type u} [TopologicalSpace X]

/-- TOP-06, Chapter 1. Subordination uses the closure of each nonzero set.
The partition has sum one on the whole base. -/
def NumerableCover {ι : Type v} (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    ∃ ρ : PartitionOfUnity ι X Set.univ, ρ.IsSubordinate U

/-- Specify the allowed trivializations by their domains, so this also
applies when the charts must preserve additional structure. -/
def NumerableBy (trivializes : Set X → Prop) : Prop :=
  ∃ (ι : Type u) (U : ι → Set X), NumerableCover U ∧ ∀ i, trivializes (U i)

variable {E : Type u} [TopologicalSpace E]

/-- The fiber model on a chart agrees with the bundle index there. -/
def NumerableBundle {I : Type u} {F : I → Type u} [∀ i, TopologicalSpace (F i)]
    (B : LocalBundle F X E) : Prop :=
  NumerableBy fun U => ∃ (i : I) (c : LocalChart B.proj (F i)),
    c.baseSet = U ∧ ∀ x ∈ U, B.index x = i

/-- Principal trivializations must intertwine the right actions. -/
def NumerablePrincipal {G : Type u} [Group G] [TopologicalSpace G]
    (B : PrincipalBundle G X E) : Prop :=
  NumerableBy fun U => ∃ c : PrincipalChart B.proj B.action, c.baseSet = U

namespace Expected
abbrev NumerableCoverType := type_of% @NumerableCover
abbrev NumerableCoverValue : NumerableCoverType := @NumerableCover
abbrev NumerableByType := type_of% @NumerableBy
abbrev NumerableByValue : NumerableByType := @NumerableBy
abbrev NumerableBundleType := type_of% @NumerableBundle
abbrev NumerableBundleValue : NumerableBundleType := @NumerableBundle
abbrev NumerablePrincipalType := type_of% @NumerablePrincipal
abbrev NumerablePrincipalValue : NumerablePrincipalType := @NumerablePrincipal
end Expected
end JointTopology.Bundles
