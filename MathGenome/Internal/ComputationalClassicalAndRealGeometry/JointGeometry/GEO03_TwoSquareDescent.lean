import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_TwoSquareDescent
import Mathlib.Algebra.Ring.Rat
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO03

private theorem natEqSumTwoSquares {n : ℕ} {a b : ℤ}
    (h : (n : ℤ) = a ^ 2 + b ^ 2) : n = a.natAbs ^ 2 + b.natAbs ^ 2 := by
  apply Int.ofNat.inj
  change (n : ℤ) = ((a.natAbs ^ 2 + b.natAbs ^ 2 : ℕ) : ℤ)
  simpa only [Int.natCast_add, Int.natCast_pow, Int.natAbs_pow_two] using h

private theorem clearTwoSquareDenominators {q : ℤ} {r s : ℚ}
    (h : (q : ℚ) = r ^ 2 + s ^ 2) :
    ∃ c : ℕ, c ≠ 0 ∧ ∃ a b : ℤ, q * (c : ℤ) ^ 2 = a ^ 2 + b ^ 2 := by
  refine ⟨r.den * s.den, Nat.mul_ne_zero r.den_nz s.den_nz,
    r.num * s.den, s.num * r.den, ?_⟩
  apply Rat.intCast_injective
  push_cast
  rw [h, ← Rat.mul_den_eq_num r, ← Rat.mul_den_eq_num s]
  ring

/-- Descend a two-square representation of a positive integer from ℚ to ℤ. -/
theorem twoIntegerSquaresOfRationalSquares (q : ℤ) (hq : 0 < q)
    (h : ∃ r s : ℚ, (q : ℚ) = r ^ 2 + s ^ 2) : ∃ a b : ℤ, q = a ^ 2 + b ^ 2 := by
  obtain ⟨r, s, hrs⟩ := h
  obtain ⟨c, hc, a, b, hab⟩ := clearTwoSquareDenominators hrs
  have hqCast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq.le
  have hqNe : q.toNat ≠ 0 := by omega
  have hprod : ((q.toNat * c ^ 2 : ℕ) : ℤ) = a ^ 2 + b ^ 2 := by
    simpa only [Int.natCast_mul, Int.natCast_pow, hqCast] using hab
  have hsum := natEqSumTwoSquares hprod
  have hval := Nat.eq_sq_add_sq_iff.mp ⟨a.natAbs, b.natAbs, hsum⟩
  have hqSum : ∃ x y : ℕ, q.toNat = x ^ 2 + y ^ 2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro p hp hpMod
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hcSq : c ^ 2 ≠ 0 := pow_ne_zero _ hc
    have hpProd : p ∈ (q.toNat * c ^ 2).primeFactors :=
      Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero hqNe hcSq) hp
    have hEven := hval p hpProd hpMod
    rw [padicValNat.mul hqNe hcSq, padicValNat.pow, Nat.even_add] at hEven
    exact hEven.mpr ⟨padicValNat p c, two_mul _⟩
  obtain ⟨x, y, hxy⟩ := hqSum
  refine ⟨x, y, ?_⟩
  rw [← hqCast]
  exact_mod_cast hxy

/-- The prime 3 has odd valuation in 6, which rules out an integer two-square representation. -/
theorem sixNotSumTwoIntegerSquares : ¬ ∃ a b : ℤ, (6 : ℤ) = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, h⟩
  have hab : (6 : ℕ) = a.natAbs ^ 2 + b.natAbs ^ 2 := natEqSumTwoSquares h
  have hp : 3 ∈ (6 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have hEven := Nat.eq_sq_add_sq_iff.mp ⟨a.natAbs, b.natAbs, hab⟩ 3 hp (by decide)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hval : padicValNat 3 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, padicValNat.mul (by decide) (by decide),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (show ¬ (3 : ℕ) ∣ 2 by decide)]
  rw [hval] at hEven
  exact (by decide : ¬ Even (1 : ℕ)) hEven

end JointGeometry.GEO03
