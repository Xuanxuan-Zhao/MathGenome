import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients

namespace OrdinaryV89
namespace SexticCoefficients

noncomputable section

abbrev epsilonThree : DirichletCharacter ℂ 3 :=
  OrdinaryV89.epsilonThree

abbrev sexticExceptionalCharacters : Set (Σ q : ℕ, DirichletCharacter ℂ q) :=
  OrdinaryV89.sexticExceptionalCharacters

abbrev sexticExceptional {q : ℕ} (ψ : DirichletCharacter ℂ q) (v : ℝ) : Prop :=
  OrdinaryV89.sexticExceptional ψ v

abbrev sexticHeight {q : ℕ} (ψ : DirichletCharacter ℂ q) (v : ℝ) : ℝ :=
  OrdinaryV89.sexticHeight ψ v

abbrev sexticRadius : ℝ :=
  OrdinaryV89.sexticRadius

abbrev sexticCoefficientTerm {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (m : ℕ) (p : Nat.Primes) (a : ℕ+) : ℂ :=
  OrdinaryV89.sexticCoefficientTerm ψ v m p a

abbrev sexticCoefficient {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (m : ℕ) : ℂ :=
  OrdinaryV89.sexticCoefficient ψ v m

end
end SexticCoefficients

private theorem epsilonThree_at_two : epsilonThree (2 : ZMod 3) = -1 := by
  have hc : ringChar (ZMod 3) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    decide
  have h := quadraticChar_neg_one (F := ZMod 3) hc
  rw [ZMod.card] at h
  have htwo : (2 : ZMod 3) = -1 := by decide
  rw [htwo]
  change ((quadraticChar (ZMod 3) (-1) : ℤ) : ℂ) = -1
  rw [h]
  have hsign : (ZMod.χ₄ (3 : ℕ) : ℤ) = -1 := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    decide
  rw [hsign, Int.cast_neg, Int.cast_one]

theorem epsilonThree_values (n : ℕ) : characterSequence epsilonThree n =
    if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  change epsilonThree (n : ZMod 3) = _
  rw [← ZMod.natCast_mod n 3]
  have hlt := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases (n % 3)
  · simpa using epsilonThree.map_zero' (by decide : (3 : ℕ) ≠ 1)
  · simp
  · simpa using epsilonThree_at_two

theorem epsilonThree_primitive : epsilonThree.IsPrimitive := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp epsilonThree.conductor_dvd_level with h | h
  · have heq := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h
    have hu : IsUnit (2 : ZMod 3) := IsUnit.mk0 _ (by decide)
    have hval : epsilonThree (2 : ZMod 3) = 1 := heq ▸ MulChar.one_apply hu
    rw [epsilonThree_at_two] at hval
    exact (neg_ne_self.mpr (one_ne_zero : (1 : ℂ) ≠ 0) hval).elim
  · exact h

end OrdinaryV89
