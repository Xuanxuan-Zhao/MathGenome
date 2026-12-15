import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import Mathlib.NumberTheory.DirichletCharacter.Basic

open LocalUniformity

namespace OrdinaryV89.OddEulerSpec

noncomputable section

/-- The character induced at the least common multiple with two. -/
def oddCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (q.lcm 2) :=
  χ.changeLevel (Nat.dvd_lcm_left q 2)

def oddCharacterType :=
  ∀ {q : ℕ}, DirichletCharacter ℂ q → DirichletCharacter ℂ (q.lcm 2)

def oddCharacterValues : Prop :=
  ∀ {q : ℕ} [NeZero q] [NeZero (q.lcm 2)] (χ : DirichletCharacter ℂ q) (n : ℕ),
    characterSequence (oddCharacter χ) n = if Odd n then characterSequence χ n else 0

/-- The coefficients before the real Dirichlet weight. -/
def twistedCoefficient {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ℂ :=
  b n * star (characterSequence χ n) * archimedeanTwist (-v) n

/-- The odd Dirichlet summand at σ = 1 + 1 / log X, extended by zero at zero. -/
def summand {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (v X : ℝ) (n : ℕ) : ℂ :=
  if Odd n then twistedCoefficient b χ v n * (↑((n : ℝ) ^ (-1 - (Real.log X)⁻¹)) : ℂ)
  else 0

def logarithmEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v X : ℝ), 3 ≤ X →
      Summable (fun n => ‖summand b χ v X n‖) ∧
      (∑' n, summand b χ v X n) ≠ 0 ∧
      |Real.log ‖∑' n, summand b χ v X n‖ -
        ∑ p ∈ (primesUpTo X).filter (fun p => 3 ≤ p),
          (twistedCoefficient b χ v p).re / (p : ℝ)| ≤ C

/-- The lower bound is uniform in the frequency, hence holds at every
polynomial height. -/
def lowerBound : Prop :=
  ∀ K : ℝ, ∃ c : ℝ, 0 < c ∧
    ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (v X : ℝ), 3 ≤ X →
      pretentiousDistanceSq b (characterTwist χ v) X ≤ K →
      c * Real.log X ≤ ‖∑' n, summand b χ v X n‖

end
end OrdinaryV89.OddEulerSpec
