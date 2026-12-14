import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeBand

namespace LocalUniformity.PrimeBand

abbrev primes := LocalUniformity.primeBand
abbrev count := LocalUniformity.primeBandCount
abbrev wordLength := LocalUniformity.primeWordLength
abbrev ValidCoefficients := @LocalUniformity.PrimeWordCoefficients
abbrev Admissible := LocalUniformity.PrimeBandAdmissible

theorem mem_primes : PrimeBandSpec.memPrimesStatement := by
  intro H p
  simp only [primeBand, Finset.mem_filter, Finset.mem_Ioc, and_comm]

theorem wordIndex_mem : PrimeBandSpec.wordIndexMemStatement := by
  intro k A B C H hcoeff _ i j p hj hp
  obtain ⟨_, hA, _, _, _, hC⟩ := hcoeff
  obtain ⟨hj_pos, hj_le⟩ := Finset.mem_Icc.mp hj
  have hp_le : p ≤ 2 * H := ((mem_primes H p).mp hp).2.2
  have hB : B i ≤ Finset.univ.sup B := Finset.le_sup (Finset.mem_univ i)
  apply Finset.mem_Icc.mpr
  constructor
  · exact Nat.add_pos_left (Nat.mul_pos hA hj_pos) _
  · calc
      A * j + B i * p ≤ A * H + B i * (2 * H) :=
        Nat.add_le_add (Nat.mul_le_mul_left A hj_le) (Nat.mul_le_mul_left (B i) hp_le)
      _ ≤ A * H + Finset.univ.sup B * (2 * H) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (2 * H) hB) _
      _ = (A + 2 * Finset.univ.sup B) * H := by
        rw [Nat.add_mul]
        ac_rfl
      _ ≤ primeWordLength C H := Nat.mul_le_mul_right H hC

end LocalUniformity.PrimeBand
