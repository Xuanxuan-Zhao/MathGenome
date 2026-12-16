import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Eis
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ShiftLimits.Analytic.PrimeIdeals.Spec

open LocalUniformity.Eisenstein

/-- Lemma B.5 for a fixed finite set of nonzero prime ideals containing the
primes above 2 and 3. The ideal norm is the cardinality of the residue ring. -/
def primeBandLowerBound : Prop :=
  ∀ S : Set (Ideal Integer), S.Finite →
    (∀ P ∈ S, P ≠ ⊥ ∧ P.IsPrime) →
    (∀ P : Ideal Integer, P ≠ ⊥ → P.IsPrime → (2 ∈ P ∨ 3 ∈ P) → P ∈ S) →
    ∃ c₀ K T₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 0 < K ∧ 2 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        K * (T / Real.log T) ≤ (Nat.card
          {P : NonzeroIdeal | P.val.IsPrime ∧ P.val ∉ S ∧
            c₀ * T < (idealNorm P : ℝ) ∧ (idealNorm P : ℝ) ≤ T} : ℝ)

end ShiftLimits.Analytic.PrimeIdeals.Spec
