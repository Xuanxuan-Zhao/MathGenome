import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Arith

open scoped BigOperators

namespace OrdinaryV89

/-! The module exports the canonical definitions from the independent Specs. -/
namespace ArithDefs

noncomputable section

abbrev ArithmeticSequence := OrdinaryV89.ArithmeticSequence
abbrev IntegerSequence := OrdinaryV89.IntegerSequence
abbrev zeroExtend := OrdinaryV89.zeroExtend
abbrev OneBounded := OrdinaryV89.OneBounded
abbrev BoundedPeriodic := OrdinaryV89.BoundedPeriodic
abbrev liouville := OrdinaryV89.liouville
abbrev moebius := OrdinaryV89.moebius
abbrev Multiplicative := OrdinaryV89.Multiplicative
abbrev CompletelyMultiplicative := OrdinaryV89.CompletelyMultiplicative
abbrev ZeroOnPositive := OrdinaryV89.ZeroOnPositive
abbrev log := OrdinaryV89.log
abbrev BlockIndex := OrdinaryV89.BlockIndex
abbrev prefixIndices := OrdinaryV89.prefixIndices
abbrev prefixAverage := OrdinaryV89.prefixAverage
abbrev K := OrdinaryV89.K

end
end ArithDefs

theorem zeroExtend_nonpositive : ArithDefsSpec.zeroExtendNonpositiveStatement := by
  intro b n hn
  simp [LocalUniformity.zeroExtend, not_lt_of_ge hn]

theorem zeroExtend_positive : ArithDefsSpec.zeroExtendPositiveStatement := by
  intro b n hn
  simp [LocalUniformity.zeroExtend, hn]

theorem mem_prefixIndices : ArithDefsSpec.memPrefixIndicesStatement := by
  intro X n
  simp only [prefixIndices, LocalUniformity.initialSegment, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hnX⟩
    exact ⟨hn, (Nat.le_floor_iff' (Nat.ne_of_gt hn)).mp hnX⟩
  · rintro ⟨hn, hnX⟩
    exact ⟨hn, Nat.le_floor hnX⟩

theorem zeroExtend_mem_K : ArithDefsSpec.zeroExtendMemKStatement := by
  intro b hb n
  change ‖zeroExtend b n‖ ≤ 1
  by_cases hn : 0 < n
  · rw [zeroExtend_positive b n hn]
    exact hb n.toNat (by omega)
  · rw [zeroExtend_nonpositive b n (le_of_not_gt hn), norm_zero]
    exact zero_le_one

theorem multiplicative_dichotomy : ArithDefsSpec.multiplicativeDichotomyStatement := by
  intro b
  constructor
  · intro hb
    by_cases hz : ZeroOnPositive b
    · exact Or.inr hz
    · have hnonzero : ∃ n : ℕ, 0 < n ∧ b n ≠ 0 := by
        by_contra h
        apply hz
        intro n hn
        by_contra hne
        exact h ⟨n, hn, hne⟩
      exact Or.inl ⟨LocalUniformity.Arith.multiplicative_at_one b hb hnonzero, hb⟩
  · rintro (hb | hz)
    · exact hb.2
    · intro m n hm hn _
      rw [hz (m * n) (Nat.mul_pos hm hn), hz m hm, hz n hn, zero_mul]

theorem zeroExtend_of_zeroOnPositive : ArithDefsSpec.zeroExtendOfZeroOnPositiveStatement := by
  intro b hb n
  by_cases hn : 0 < n
  · rw [zeroExtend_positive b n hn]
    exact hb n.toNat (by omega)
  · exact zeroExtend_nonpositive b n (le_of_not_gt hn)

theorem prefixAverage_of_zeroOnPositive : ArithDefsSpec.prefixAverageOfZeroOnPositiveStatement := by
  intro b hb X
  have hsum : ∑ n ∈ prefixIndices X, b n = 0 :=
    Finset.sum_eq_zero fun n hn => hb n ((mem_prefixIndices X n).mp hn).1
  simp [prefixAverage, hsum]

theorem liouville_completelyMultiplicative :
    ArithDefsSpec.liouvilleCompletelyMultiplicativeStatement :=
  ⟨LocalUniformity.Arith.liouville_one, LocalUniformity.Arith.liouville_completely_multiplicative⟩

theorem moebius_multiplicative : ArithDefsSpec.moebiusMultiplicativeStatement :=
  ⟨LocalUniformity.Arith.moebius_one, LocalUniformity.Arith.moebius_multiplicative⟩

theorem moebius_piecewise : ArithDefsSpec.moebiusPiecewiseStatement := by
  intro n hn
  calc
    moebius n = moebius n ^ 2 * liouville n :=
      LocalUniformity.Arith.moebius_eq_sq_mul_liouville n hn
    _ = if Squarefree n then liouville n else 0 := by
      rw [LocalUniformity.Arith.moebius_sq n hn]
      split <;> simp_all

end OrdinaryV89
