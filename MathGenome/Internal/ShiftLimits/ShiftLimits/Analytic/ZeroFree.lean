import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.ZeroFree
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ZeroFree
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Analytic.ZeroFree

theorem zero_free_strip : ZeroFreeSpec.zeroFreeStrip :=
  OrdinaryV89.ZeroFree.zero_free_strip

theorem exceptional_zero_free_strip : ZeroFreeSpec.exceptionalZeroFreeStrip := by
  obtain ⟨δ, hδ, hwidth⟩ := OrdinaryV89.LCompact.exceptionalZeroFreeStrip
  refine ⟨δ, hδ, fun s hs ht ↦ ⟨?_, ?_⟩⟩
  · by_cases h : s = 1
    · subst s
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
    · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne h]
      refine mul_ne_zero (sub_ne_zero.mpr h)
        (hwidth (1 : DirichletCharacter ℂ 1) s ⟨?_, ht⟩ hs (.inr h))
      simp [OrdinaryV89.sexticExceptionalCharacters]
  · refine hwidth OrdinaryV89.epsilonThree s ⟨?_, ht⟩ hs (.inl (by decide))
    simp [OrdinaryV89.sexticExceptionalCharacters]

open private eulerFactor_ne_zero from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ZeroFree

theorem euler_factors_nonvanishing : ZeroFreeSpec.eulerFactorsNonvanishing := by
  intro q Q _ ψ s hs
  exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
    eulerFactor_ne_zero ψ (Nat.prime_of_mem_primeFactors hp) hs

end ShiftLimits.Analytic.ZeroFree
