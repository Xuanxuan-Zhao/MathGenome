import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTests
import Mathlib.NumberTheory.Bertrand

namespace OrdinaryV89.CodingTests

noncomputable section

abbrev dyadic : CodingTestsSpec.dyadicType := CodingTestsSpec.dyadic
abbrev validBase : CodingTestsSpec.validBaseType := CodingTestsSpec.validBase
abbrev validDilates : CodingTestsSpec.validDilatesType := CodingTestsSpec.validDilates
abbrev intervalPrimes : CodingTestsSpec.intervalPrimesType := CodingTestsSpec.intervalPrimes
abbrev testPrimes : CodingTestsSpec.testPrimesType := CodingTestsSpec.testPrimes
abbrev testDilates : CodingTestsSpec.testDilatesType := CodingTestsSpec.testDilates
abbrev uniformAverage : CodingTestsSpec.uniformAverageType := @CodingTestsSpec.uniformAverage
abbrev starredLength : CodingTestsSpec.starredLengthType := CodingTestsSpec.starredLength
abbrev starredRowAverage : CodingTestsSpec.starredRowAverageType := @CodingTestsSpec.starredRowAverage
abbrev starredIntervalAverage : CodingTestsSpec.starredIntervalAverageType :=
  @CodingTestsSpec.starredIntervalAverage

@[simp] theorem memIntervalPrimes (X : ℕ) (p : Nat.Primes) :
    p ∈ intervalPrimes X ↔ X < p.val ∧ p.val ≤ 2 * X := by
  change p ∈ (Finset.Ioc X (2 * X)).subtype Nat.Prime ↔ _
  exact Finset.mem_subtype.trans Finset.mem_Ioc

private theorem intervalPrimesNonempty (X : ℕ) (hX : 0 < X) :
    (intervalPrimes X).Nonempty := by
  obtain ⟨p, hprime, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul X (Nat.ne_of_gt hX)
  refine ⟨⟨p, hprime⟩, (memIntervalPrimes X ⟨p, hprime⟩).2 ⟨hlo, hhi⟩⟩

theorem testPrimesNonempty (B P : ℕ) (hB : 0 < B) (hP : 0 < P) (A : TestFamily) :
    (testPrimes B P A).Nonempty := by
  cases A
  · exact intervalPrimesNonempty (B * P) (Nat.mul_pos hB hP)
  · exact intervalPrimesNonempty P hP
  · exact intervalPrimesNonempty (16 * P) (Nat.mul_pos (by decide) hP)

theorem testPrimesDisjoint (B P : ℕ) (hB : 64 ≤ B) (A A' : TestFamily) (h : A ≠ A') :
    Disjoint (testPrimes B P A) (testPrimes B P A') := by
  have hBP : 64 * P ≤ B * P := Nat.mul_le_mul_right P hB
  rw [Finset.disjoint_left]
  intro p hp hp'
  cases A <;> cases A' <;>
    simp_all only [testPrimes, CodingTestsSpec.testPrimes, memIntervalPrimes, ne_eq, not_true_eq_false] <;>
    omega

theorem testDilatesValid (E : Finset ℕ) (hE : validDilates E) (A : TestFamily) :
    validDilates (testDilates E A) := by
  cases A
  · simp [testDilates, CodingTestsSpec.testDilates, validDilates, CodingTestsSpec.validDilates]
  · exact hE
  · simp [testDilates, CodingTestsSpec.testDilates, validDilates, CodingTestsSpec.validDilates]

theorem starredLengthPos (P N : ℕ) (hP : 0 < P) (hN : 0 < N) :
    0 < starredLength P N :=
  Nat.mul_pos hP (Nat.sqrt_pos.mpr hN)

end

end OrdinaryV89.CodingTests
