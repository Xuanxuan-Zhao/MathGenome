import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApGroupOrders
import Mathlib.RingTheory.IntegralDomain

namespace OrdinaryV89.ApGroupOrders

open scoped Pointwise
open MulOpposite

theorem leftCosetsPartition {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (⋃ g : G, g • (H : Set G)) = Set.univ ∧
    (∀ g : G, Nat.card ↥(g • (H : Set G)) = Nat.card H) ∧
    (∀ g h : G, g • (H : Set G) = h • (H : Set G) ∨
      Disjoint (g • (H : Set G)) (h • (H : Set G))) := by
  refine ⟨Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨g, mem_own_leftCoset H.toSubmonoid g⟩,
    fun g => Nat.card_congr (Subgroup.leftCosetEquivSubgroup g), ?_⟩
  intro g h
  by_cases heq : g • (H : Set G) = h • (H : Set G)
  · exact Or.inl heq
  · refine Or.inr (Set.disjoint_left.mpr fun {x} hg hh => heq ?_)
    rw [mem_leftCoset_iff] at hg hh
    apply (leftCoset_eq_iff H).mpr
    simpa using H.mul_mem hg (H.inv_mem hh)

theorem rightCosetsPartition {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    (⋃ g : G, op g • (H : Set G)) = Set.univ ∧
    (∀ g : G, Nat.card ↥(op g • (H : Set G)) = Nat.card H) ∧
    (∀ g h : G, op g • (H : Set G) = op h • (H : Set G) ∨
      Disjoint (op g • (H : Set G)) (op h • (H : Set G))) := by
  refine ⟨Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ⟨g, mem_own_rightCoset H.toSubmonoid g⟩,
    fun g => Nat.card_congr (Subgroup.rightCosetEquivSubgroup g), ?_⟩
  intro g h
  by_cases heq : op g • (H : Set G) = op h • (H : Set G)
  · exact Or.inl heq
  · refine Or.inr (Set.disjoint_left.mpr fun {x} hg hh => heq ?_)
    rw [mem_rightCoset_iff] at hg hh
    apply (rightCoset_eq_iff H).mpr
    simpa using H.mul_mem (H.inv_mem hh) hg

theorem orderOfDvdCard {G : Type*} [Group G] [Finite G] (g : G) :
    orderOf g ∣ Nat.card G :=
  orderOf_dvd_natCard g

theorem orderOfMulOfCoprime {G : Type*} [Group G] (g h : G) (hcomm : Commute g h)
    (hcop : Nat.Coprime (orderOf g) (orderOf h)) :
    orderOf (g * h) = orderOf g * orderOf h :=
  hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop

theorem existsOrderOfEqLcm {G : Type*} [CommGroup G] [Fintype G] :
    ∃ g : G, orderOf g = (Finset.univ : Finset G).lcm orderOf := by
  rw [Monoid.lcm_orderOf_eq_exponent]
  exact Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite

theorem fieldSubgroupCyclic {K : Type*} [Field K] (H : Subgroup Kˣ) [Finite H] :
    Nat.card H = Monoid.exponent H ∧ IsCyclic H := by
  classical
  let := Fintype.ofFinite H
  let embed : H →* K := (Units.coeHom K).comp H.subtype
  have hinj : Function.Injective embed := Units.val_injective.comp Subtype.val_injective
  have hpos : 0 < Monoid.exponent H := Monoid.ExponentExists.of_finite.exponent_pos
  have hcard : Nat.card H ≤ Monoid.exponent H := by
    calc
      Nat.card H = (Finset.univ.filter fun g : H => g ^ Monoid.exponent H = 1).card := by
        simp [Nat.card_eq_fintype_card, Monoid.pow_exponent_eq_one]
      _ ≤ (Polynomial.nthRoots (Monoid.exponent H) (embed 1)).card :=
        card_nthRoots_subgroup_units embed hinj hpos 1
      _ ≤ Monoid.exponent H := Polynomial.card_nthRoots _ _
  have heq : Nat.card H = Monoid.exponent H :=
    le_antisymm hcard (Nat.le_of_dvd (Nat.card_pos (α := H)) Group.exponent_dvd_nat_card)
  exact ⟨heq, IsCyclic.of_exponent_eq_card heq.symm⟩

end OrdinaryV89.ApGroupOrders
