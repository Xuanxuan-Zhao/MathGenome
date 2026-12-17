import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RegularExtension
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailTable

namespace ArithmeticShiftLaws.IntrinsicTailSpec

open CoreSpec GermsSpec RegularExtensionSpec PrimeSpacesSpec TailTableSpec

/-- The intrinsic decomposition of a nonzero function of finite coprime rank.
The extension of the prime-power labels is unique on the positive integers
avoiding the exceptional primes. The table is determined on the entire dual. -/
def intrinsicDecompositionStatement : Prop :=
  ∀ (F : ℕ → ℂ), (∃ n : ℕ, 0 < n ∧ F n ≠ 0) → coprimeRank F < ⊤ →
    ∃ Q₀ : Finset ℕ, (Q₀ : Set ℕ) = exceptionalPrimes F ∧
      FiniteDimensional ℂ (RowDual F) ∧
      tailRank F = (Module.finrank ℂ (RowDual F) : ℕ∞) ∧
      (∀ p : Q₀, FiniteDimensional ℂ (PrimeSpace F p.val)) ∧
      ∃ I : IntrinsicData F, (∀ J : IntrinsicData F, J = I) ∧
        letI := I.toGermAlgebra.toCommRing
        let G := regularTailMap F I Q₀
        IsMultiplicative G ∧
        (∀ (p : ℕ) (hp : IsRegularPrime F p) (ν : ℕ) (hν : 0 < ν),
          G (p ^ ν) = regularLabel F p hp ν hν) ∧
        (∀ H : ℕ → RowDual F, H 1 = rowEvalOne F →
          (∀ u v : ℕ, 0 < u → 0 < v → Avoids u Q₀ → Avoids v Q₀ →
            u.Coprime v → H (u * v) = H u * H v) →
          (∀ (p : ℕ) (hp : IsRegularPrime F p) (ν : ℕ) (hν : 0 < ν),
            H (p ^ ν) = regularLabel F p hp ν hν) →
          ∀ v : ℕ, 0 < v → Avoids v Q₀ → H v = G v) ∧
        (∀ S : Finset ℕ, IsPrimeSet S → Q₀ ⊆ S →
          Submodule.span ℂ {w | ∃ v : ℕ, 0 < v ∧ Avoids v S ∧ G v = w} = ⊤) ∧
        (∀ (s v : ℕ) (hs : 0 < s), SupportedOnPrimes s Q₀ → 0 < v → Avoids v Q₀ →
          F (s * v) = G v (row F ⟨s, hs⟩)) ∧
        (∃! T : TailTable F Q₀, IsTailTable F Q₀ T)

end ArithmeticShiftLaws.IntrinsicTailSpec
