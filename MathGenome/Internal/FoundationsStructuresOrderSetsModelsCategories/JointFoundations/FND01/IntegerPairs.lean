import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.IntegerPairs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.C02_02
import Mathlib.Tactic.Ring

namespace JointFoundations.FND01.IntegerPairs

theorem kernel_iff (p q : ℕ × ℕ) : balance.r p q ↔ diff p = diff q := by
  change p.1 + q.2 = q.1 + p.2 ↔ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2
  omega

theorem diff_surjective : Function.Surjective diff := by
  intro z
  refine ⟨(z.toNat, (-z).toNat), ?_⟩
  change (z.toNat : ℤ) - (-z).toNat = z
  omega

theorem pair_eq_iff (a b c d : ℕ) : pair a b = pair c d ↔ a + d = c + b :=
  C02_02.projection_eq_iff balance (a,b) (c,d)

@[simp] theorem equiv_pair (a b : ℕ) : ringEquivInt (pair a b) = (a : ℤ) - b := rfl

theorem equiv_le (x y : Z) : ringEquivInt x ≤ ringEquivInt y ↔ x ≤ y := Iff.rfl

theorem domain : IsDomain Z := instDomain

theorem ordered : IsStrictOrderedRing Z := instOrdered

theorem pair_add (a b c d : ℕ) : pair a b + pair c d = pair (a+c) (b+d) := by
  apply ringEquivInt.injective
  simp only [map_add, equiv_pair, Nat.cast_add]
  ring

theorem pair_neg (a b : ℕ) : -pair a b = pair b a := by
  apply ringEquivInt.injective
  rw [map_neg, equiv_pair, equiv_pair, neg_sub]

theorem pair_mul (a b c d : ℕ) :
    pair a b * pair c d = pair (a*c+b*d) (a*d+b*c) := by
  apply ringEquivInt.injective
  simp only [map_mul, equiv_pair, Nat.cast_add, Nat.cast_mul]
  ring

theorem pair_zero : pair 0 0 = 0 := by
  apply ringEquivInt.injective
  simp

theorem pair_one : pair 1 0 = 1 := by
  apply ringEquivInt.injective
  simp

theorem pos_iff (x : Z) : 0 < x ↔ ∃ n : ℕ, 0 < n ∧ x = pair n 0 := by
  change ringEquivInt 0 < ringEquivInt x ↔ _
  rw [map_zero]
  constructor
  · intro h
    refine ⟨(ringEquivInt x).toNat, by omega, ringEquivInt.injective ?_⟩
    rw [equiv_pair]
    omega
  · rintro ⟨n, hn, rfl⟩
    rw [equiv_pair]
    omega

@[simp] theorem equiv_j (n : ℕ) : ringEquivInt (j n) = (n : ℤ) := by
  change ringEquivInt (n : Z) = _
  exact map_natCast ringEquivInt n

theorem j_pair (n : ℕ) : j n = pair n 0 := by
  apply ringEquivInt.injective
  simp

theorem j_strictMono : StrictMono j := by
  intro n m h
  change ringEquivInt (j n) < ringEquivInt (j m)
  rw [equiv_j, equiv_j]
  omega

theorem j_injective : Function.Injective j := j_strictMono.injective

theorem j_le_iff (n m : ℕ) : j n ≤ j m ↔ n ≤ m := j_strictMono.le_iff_le

end JointFoundations.FND01.IntegerPairs
