import Mathlib.Algebra.Ring.Periodic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Binomial

namespace ShiftLimits.Specs.Classical.Periods

open scoped Pointwise
open MulOpposite

universe u

def leftCosetsPartition : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (H : Subgroup G),
    (⋃ g : G, g • (H : Set G)) = Set.univ ∧
    (∀ g : G, Nat.card ↥(g • (H : Set G)) = Nat.card H) ∧
    (∀ g h : G, g • (H : Set G) = h • (H : Set G) ∨
      Disjoint (g • (H : Set G)) (h • (H : Set G)))

def rightCosetsPartition : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (H : Subgroup G),
    (⋃ g : G, op g • (H : Set G)) = Set.univ ∧
    (∀ g : G, Nat.card ↥(op g • (H : Set G)) = Nat.card H) ∧
    (∀ g h : G, op g • (H : Set G) = op h • (H : Set G) ∨
      Disjoint (op g • (H : Set G)) (op h • (H : Set G)))

def orderOfDvdCard : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (g : G), orderOf g ∣ Nat.card G

def orderOfMulOfCoprime : Prop :=
  ∀ {G : Type u} [Group G] (g h : G), Commute g h →
    Nat.Coprime (orderOf g) (orderOf h) → orderOf (g * h) = orderOf g * orderOf h

def existsOrderOfEqLcm : Prop :=
  ∀ {G : Type u} [CommGroup G] [Finite G],
    letI : Fintype G := Fintype.ofFinite G
    ∃ g : G, orderOf g = (Finset.univ : Finset G).lcm orderOf

/-- The nonzero multiplicative group of the field is represented by its units. -/
def fieldSubgroupCyclic : Prop :=
  ∀ {K : Type u} [Field K] (H : Subgroup Kˣ) [Finite H],
    letI : Fintype H := Fintype.ofFinite H
    Nat.card H = (Finset.univ : Finset H).lcm orderOf ∧ IsCyclic H

def cardDvdChoose : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (k j : ℕ), 0 < j → j ≤ k →
    Nat.card G ∣ Nat.choose (k.factorial * Nat.card G) j

def chooseNeg : Prop :=
  ∀ (a j : ℕ), 0 < a →
    Ring.choose (-(a : ℤ)) j = (-1 : ℤ) ^ j * (Nat.choose (a + j - 1) j : ℤ)

def chooseModEq : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (k j : ℕ) (n : ℤ), j ≤ k →
    Ring.choose (n + (↑(k.factorial * Nat.card G) : ℤ)) j ≡
      Ring.choose n j [ZMOD (Nat.card G : ℤ)]

/-- `List.ofFn` lists the factors in increasing index order from zero through k. -/
def wordPeriodic : Prop :=
  ∀ {G : Type u} [Group G] [Finite G] (k : ℕ) (c : Fin (k + 1) → G),
    Function.Periodic (fun n : ℤ => (List.ofFn fun j => c j ^ Ring.choose n j.val).prod)
      (↑(k.factorial * Nat.card G) : ℤ)

end ShiftLimits.Specs.Classical.Periods
