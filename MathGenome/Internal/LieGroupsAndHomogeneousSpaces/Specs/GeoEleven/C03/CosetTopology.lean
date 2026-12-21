import Mathlib.Topology.Algebra.Group.Quotient

open Topology

namespace Specs.GeoEleven.C03

universe u

/-- The canonical projection to the space of left cosets is an open quotient map. -/
def isOpenQuotientMap_cosetMk_statement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G), IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ H)

/-- The left-coset space of a closed subgroup is Hausdorff. -/
def t2Space_coset_statement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (H : Subgroup G), IsClosed (H : Set G) → T2Space (G ⧸ H)

/-- The left-coset space of a second-countable topological group is second countable. -/
def secondCountableTopology_coset_statement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] (H : Subgroup G), SecondCountableTopology (G ⧸ H)

end Specs.GeoEleven.C03
