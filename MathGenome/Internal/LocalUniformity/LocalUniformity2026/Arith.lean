import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Arith

namespace LocalUniformity.Arith

theorem multiplicative_at_one (f : ArithmeticSequence) (hf : CoprimeMultiplicative f)
    (hnonzero : ∃ n : ℕ, 0 < n ∧ f n ≠ 0) : f 1 = 1 := by
  obtain ⟨n, hn, hne⟩ := hnonzero
  have h := hf n 1 hn Nat.one_pos (Nat.coprime_one_right n)
  rw [mul_one] at h
  apply mul_left_cancel₀ hne
  exact h.symm.trans (mul_one _).symm

theorem liouville_completely_multiplicative : CompletelyMultiplicative liouville := by
  intro m n _ _
  unfold liouville
  exact_mod_cast ArithmeticFunction.liouville_apply_mul m n

theorem liouville_one : liouville 1 = 1 := by
  unfold liouville
  exact_mod_cast ArithmeticFunction.liouville_apply_one

theorem liouville_prime_pow (p : ℕ) (hp : p.Prime) (a : ℕ) :
    liouville (p ^ a) = (-1 : ℂ) ^ a := by
  rw [liouville_eq_parity (p ^ a) (pow_pos hp.pos _),
    ArithmeticFunction.cardFactors_apply_prime_pow hp]

theorem liouville_prime (p : ℕ) (hp : p.Prime) : liouville p = -1 := by
  simpa using liouville_prime_pow p hp 1

theorem liouville_one_bounded : OneBounded liouville := by
  intro n hn
  rw [liouville_eq_parity n hn, norm_pow]
  simp

theorem liouville_sq (n : ℕ) (hn : 0 < n) : liouville n ^ 2 = 1 := by
  rw [liouville_eq_parity n hn, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

theorem liouville_pow (n : ℕ) (hn : 0 < n) (e : ℕ) :
    liouville n ^ e = if Odd e then liouville n else 1 := by
  classical
  rcases Nat.even_or_odd e with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)]
    obtain ⟨k, rfl⟩ := he
    rw [← two_mul, pow_mul, liouville_sq n hn, one_pow]
  · rw [ite_eq_left ho]
    obtain ⟨k, rfl⟩ := ho
    rw [pow_succ, pow_mul, liouville_sq n hn, one_pow, one_mul]

theorem moebius_multiplicative : CoprimeMultiplicative moebius := by
  intro m n _ _ h
  unfold moebius
  exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h

theorem moebius_one : moebius 1 = 1 := by
  unfold moebius
  exact_mod_cast ArithmeticFunction.moebius_apply_one

theorem moebius_prime (p : ℕ) (hp : p.Prime) : moebius p = -1 := by
  unfold moebius
  exact_mod_cast ArithmeticFunction.moebius_apply_prime hp

theorem moebius_prime_pow (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : 2 ≤ a) :
    moebius (p ^ a) = 0 := by
  have hzero : a ≠ 0 := by omega
  have hone : a ≠ 1 := by omega
  unfold moebius
  exact_mod_cast (ArithmeticFunction.moebius_apply_prime_pow hp hzero).trans (ite_eq_right hone)

theorem moebius_one_bounded : OneBounded moebius := by
  intro n _
  rw [moebius, Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

theorem moebius_sq (n : ℕ) (_ : 0 < n) :
    moebius n ^ 2 = if Squarefree n then (1 : ℂ) else 0 := by
  classical
  simpa [moebius, apply_ite (Int.cast : ℤ → ℂ)] using
    congrArg (Int.cast : ℤ → ℂ) (ArithmeticFunction.moebius_sq (n := n))

theorem moebius_pow (n : ℕ) (hn : 0 < n) (e : ℕ) (he : 0 < e) :
    moebius n ^ e = moebius n ^ 2 * liouville n ^ e := by
  classical
  rw [moebius_sq n hn]
  by_cases hs : Squarefree n
  · have h : moebius n = liouville n := by
      unfold moebius liouville
      rw [ArithmeticFunction.moebius_apply_of_squarefree hs,
        ArithmeticFunction.liouville_apply hn.ne']
    rw [ite_eq_left hs, h, one_mul]
  · simp [hs, moebius, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs, he.ne']

theorem moebius_eq_sq_mul_liouville (n : ℕ) (hn : 0 < n) :
    moebius n = moebius n ^ 2 * liouville n := by
  simpa using moebius_pow n hn 1 Nat.one_pos

end LocalUniformity.Arith
