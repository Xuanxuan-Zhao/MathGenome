import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FractionOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.PositiveFractions
import Mathlib.Algebra.Order.Ring.Cone

namespace JointFoundations.FND07.FractionOrder
open PositiveFractions
universe u v

theorem comparison (R : Type u) [CommRing R] [LinearOrder R]
    (K : Type v) [Field K] [Algebra R K] (o : LinearOrder K)
    (ho : Extends R K o) (p q : Pair R) :
    o.le (evalPair K p) (evalPair K q) ↔ p.1 * q.2.val ≤ q.1 * p.2.val := by
  let := o
  have : IsStrictOrderedRing K := ho.1
  have pos (b : R) (hb : 0 < b) : 0 < algebraMap R K b := by
    rw [← map_zero (algebraMap R K), lt_iff_le_not_ge, ho.2, ho.2]
    exact ⟨hb.le, hb.not_ge⟩
  change evalPair K p ≤ evalPair K q ↔ _
  unfold evalPair
  rw [div_le_div_iff₀ (pos _ p.2.property) (pos _ q.2.property), ← map_mul, ← map_mul, ho.2]

variable (R : Type u) [CommRing R] [IsDomain R] [LinearOrder R] [IsOrderedAddMonoid R]
    (prod : ∀ a b : R, 0 < a → 0 < b → 0 < a * b)
    (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]

include prod in
theorem unique_order : ∃! o : LinearOrder K, Extends R K o := by
  classical
  have h1 := unit_pos R prod
  have : ZeroLEOneClass R := ⟨h1.le⟩
  have : IsStrictOrderedRing R := .of_mul_pos prod
  let P : Set K := {x | ∃ p : Pair R, evalPair K p = x ∧ 0 ≤ p.1}
  have sign (p : Pair R) : evalPair K p ∈ P ↔ 0 ≤ p.1 := by
    constructor
    · rintro ⟨q, h, hq⟩
      rw [← mul_nonneg_iff_of_pos_right q.2.property, ← (eval_eq_iff R K q p).mp h]
      exact mul_nonneg hq p.2.property.le
    · exact fun h => ⟨p, rfl, h⟩
  have base (a : R) : algebraMap R K a ∈ P ↔ 0 ≤ a := by
    rw [← eval_base R K h1 a, sign]
  let C : RingCone K := {
    carrier := P
    zero_mem' := by simpa using (base 0).2 le_rfl
    one_mem' := by simpa using (base 1).2 h1.le
    add_mem' := by
      rintro _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
      rw [eval_add R K prod]
      exact (sign _).2 (add_nonneg (mul_nonneg hp q.2.property.le) (mul_nonneg hq p.2.property.le))
    mul_mem' := by
      rintro _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
      rw [eval_mul R K prod]
      exact (sign _).2 (mul_nonneg hp hq)
    eq_zero_of_mem_of_neg_mem' := by
      rintro _ ⟨p, rfl, hp⟩ hn
      change -evalPair K p ∈ P at hn
      rw [eval_neg R K, sign] at hn
      have he : p.1 = 0 := le_antisymm (neg_nonneg.mp hn) hp
      simp [evalPair, he]
  }
  have : HasMemOrNegMem C := by
    constructor
    intro x
    obtain ⟨p, rfl⟩ := positive_rep R K x
    rcases le_total 0 p.1 with h | h
    · exact Or.inl ((sign p).2 h)
    · right
      rw [eval_neg R K]
      exact (sign _).2 (neg_nonneg.mpr h)
  let o : LinearOrder K := .mkOfAddGroupCone C
  have : IsOrderedRing K := .mkOfCone C
  have ho : Extends R K o := by
    refine ⟨inferInstance, fun a b => ?_⟩
    change algebraMap R K b - algebraMap R K a ∈ P ↔ a ≤ b
    rw [← map_sub, base, sub_nonneg]
  refine ⟨o, ho, ?_⟩
  intro o' ho'
  apply LinearOrder.ext
  intro x y
  obtain ⟨p, rfl⟩ := positive_rep R K x
  obtain ⟨q, rfl⟩ := positive_rep R K y
  exact (comparison R K o' ho' p q).trans (comparison R K o ho p q).symm

theorem le_iff_crossLE (o : LinearOrder K) (ho : Extends R K o) (x y : K) :
    o.le x y ↔ crossLE R K x y := by
  constructor
  · obtain ⟨p, rfl⟩ := positive_rep R K x
    obtain ⟨q, rfl⟩ := positive_rep R K y
    exact fun h => ⟨p, q, rfl, rfl, (comparison R K o ho p q).mp h⟩
  · rintro ⟨p, q, rfl, rfl, h⟩
    exact (comparison R K o ho p q).mpr h

include prod in
theorem crossLE_iff (p q : Pair R) :
    crossLE R K (evalPair K p) (evalPair K q) ↔ p.1 * q.2.val ≤ q.1 * p.2.val := by
  obtain ⟨o, ho, _⟩ := unique_order R prod K
  exact (le_iff_crossLE R K o ho _ _).symm.trans (comparison R K o ho p q)

include prod in
theorem canonical_order :
    ∃ o : LinearOrder (FractionRing R), Extends R (FractionRing R) o ∧
      ∀ x y, o.le x y ↔ crossLE R (FractionRing R) x y := by
  obtain ⟨o, ho, _⟩ := unique_order R prod (FractionRing R)
  exact ⟨o, ho, le_iff_crossLE R (FractionRing R) o ho⟩

end JointFoundations.FND07.FractionOrder
