import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace OrdinaryV89.Specs.ApGroupOrders

open scoped Pointwise
open MulOpposite

/-- The left cosets of a subgroup cover the group, have cardinality `Nat.card H`,
and two left cosets are either equal or disjoint. -/
def leftCosetsPartition : Prop :=
  ∀ {G : Type*} [Group G] [Finite G] (H : Subgroup G),
    (⋃ g : G, g • (H : Set G)) = Set.univ ∧
    (∀ g : G, Nat.card ↥(g • (H : Set G)) = Nat.card H) ∧
    (∀ g h : G, g • (H : Set G) = h • (H : Set G) ∨
      Disjoint (g • (H : Set G)) (h • (H : Set G)))

/-- The same partition statement for right cosets. -/
def rightCosetsPartition : Prop :=
  ∀ {G : Type*} [Group G] [Finite G] (H : Subgroup G),
    (⋃ g : G, op g • (H : Set G)) = Set.univ ∧
    (∀ g : G, Nat.card ↥(op g • (H : Set G)) = Nat.card H) ∧
    (∀ g h : G, op g • (H : Set G) = op h • (H : Set G) ∨
      Disjoint (op g • (H : Set G)) (op h • (H : Set G)))

def orderOfDvdCard : Prop :=
  ∀ {G : Type*} [Group G] [Finite G] (g : G), orderOf g ∣ Nat.card G

def orderOfMulOfCoprime : Prop :=
  ∀ {G : Type*} [Group G] (g h : G), Commute g h →
    Nat.Coprime (orderOf g) (orderOf h) → orderOf (g * h) = orderOf g * orderOf h

def existsOrderOfEqLcm : Prop :=
  ∀ {G : Type*} [CommGroup G] [Fintype G],
    ∃ g : G, orderOf g = (Finset.univ : Finset G).lcm orderOf

/-- The multiplicative group of a field is its group of units. On a finite subgroup,
the exponent is the least common multiple of the element orders. -/
def fieldSubgroupCyclic : Prop :=
  ∀ {K : Type*} [Field K] (H : Subgroup Kˣ) [Finite H],
    Nat.card H = Monoid.exponent H ∧ IsCyclic H

end OrdinaryV89.Specs.ApGroupOrders
