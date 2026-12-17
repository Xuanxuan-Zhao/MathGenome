import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DivisibilityMinimum

namespace ArithmeticShiftLaws.RankExamplesSpec

open CoreSpec

/-- An arbitrary sequence at the positive powers of one prime is compatible with rank one. -/
def exists_rankOne_with_primePowerValuesStatement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ values : ℕ → ℂ,
    ∃ F : ℕ → ℂ, IsMultiplicative F ∧ coprimeRank F = 1 ∧
      ∀ k : ℕ, 0 < k → F (p ^ k) = values k

/-- The indicator of divisibility by a prime can be lost by restricting both lists. -/
def prime_divisibility_rank_restrictionsStatement : Prop :=
  ∀ p : ℕ, p.Prime →
    let F := DivisibilityMinimumSpec.divisibilityIndicator p
    (∃ n : ℕ, 0 < n ∧ F n ≠ 0) ∧
      restrictedCoprimeRank F {p} = 1 ∧
      ∀ (m n : ℕ) (a : Fin m → ℕ+) (b : Fin n → ℕ+), Admissible a b →
        (∀ i, Avoids (a i : ℕ) {p}) → (∀ j, Avoids (b j : ℕ) {p}) →
        rectangleMatrix F a b = 0

end ArithmeticShiftLaws.RankExamplesSpec
