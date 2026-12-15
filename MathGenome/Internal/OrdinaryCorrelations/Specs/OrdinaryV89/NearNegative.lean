import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

namespace OrdinaryV89.NearNegativeSpec

/-- The strong aperiodicity conclusion of Theorem 1.6 under its near-negative
prime-series hypothesis. The character and frequency are fixed in the series. -/
def nearNegativeStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q) (β : ℝ),
      Summable (fun p : ℕ => if p.Prime then
        (1 + (b p * star (characterTwist ψ β p)).re) / (p : ℝ) else 0) →
      D b

/-- The strong aperiodicity conclusion of Theorem 1.6 under divergence of the
sum of radial defects on the primes. -/
def divergentRadialDefectsStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    (¬ Summable (fun p : ℕ => if p.Prime then (1 - ‖b p‖) / (p : ℝ) else 0)) →
    D b

end OrdinaryV89.NearNegativeSpec
