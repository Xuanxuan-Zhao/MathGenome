import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Data.Nat.Cast.Basic

namespace JointFoundations.FND01.IntegerPairs

def balance : Setoid (ℕ × ℕ) where
  r p q := p.1 + q.2 = q.1 + p.2
  iseqv := ⟨fun _ => rfl, fun h => h.symm, by
    intro p q r hp hq
    omega⟩

def Z := Quotient balance

def pair (a b : ℕ) : Z := Quotient.mk balance (a, b)

def diff (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

def equivInt : Z ≃ ℤ where
  toFun := Quotient.lift diff (by
    intro p q h
    change p.1 + q.2 = q.1 + p.2 at h
    unfold diff
    omega)
  invFun z := pair z.toNat (-z).toNat
  left_inv x := by
    refine Quotient.inductionOn (s := balance) x ?_
    intro p
    apply Quotient.sound
    change (diff p).toNat + p.2 = p.1 + (-(diff p)).toNat
    unfold diff
    omega
  right_inv z := by
    change (z.toNat : ℤ) - (-z).toNat = z
    omega

instance instRing : CommRing Z := equivInt.commRing
instance instOrder : LinearOrder Z := LinearOrder.lift' equivInt equivInt.injective

def ringEquivInt : Z ≃+* ℤ := equivInt.ringEquiv

instance instDomain : IsDomain Z := equivInt.isDomain

instance instOrdered : IsStrictOrderedRing Z :=
  Function.Injective.isStrictOrderedRing ringEquivInt (map_zero _) (map_one _)
    (map_add _) (map_mul _) .rfl .rfl

def j : ℕ →+* Z := Nat.castRingHom Z

end JointFoundations.FND01.IntegerPairs

open JointFoundations.FND01.IntegerPairs

namespace Specs.JointFoundations.FND01.IntegerPairs

def kernel_iff : Prop := ∀ p q, balance.r p q ↔ diff p = diff q

def diff_surjective : Prop := Function.Surjective diff

def pair_eq_iff : Prop := ∀ a b c d, pair a b = pair c d ↔ a + d = c + b

def equiv_pair : Prop := ∀ a b, ringEquivInt (pair a b) = (a : ℤ) - b

def equiv_le : Prop := ∀ x y, ringEquivInt x ≤ ringEquivInt y ↔ x ≤ y

def domain : Prop := IsDomain Z

def ordered : Prop := IsStrictOrderedRing Z

def pair_add : Prop := ∀ a b c d, pair a b + pair c d = pair (a+c) (b+d)

def pair_neg : Prop := ∀ a b, -pair a b = pair b a

def pair_mul : Prop := ∀ a b c d,
  pair a b * pair c d = pair (a*c+b*d) (a*d+b*c)

def pair_zero : Prop := pair 0 0 = 0

def pair_one : Prop := pair 1 0 = 1

def pos_iff : Prop := ∀ x : Z, 0 < x ↔ ∃ n : ℕ, 0 < n ∧ x = pair n 0

def j_pair : Prop := ∀ n, j n = pair n 0

def equiv_j : Prop := ∀ n, ringEquivInt (j n) = (n : ℤ)

def j_strictMono : Prop := StrictMono j

def j_injective : Prop := Function.Injective j

def j_le_iff : Prop := ∀ n m, j n ≤ j m ↔ n ≤ m

end Specs.JointFoundations.FND01.IntegerPairs
