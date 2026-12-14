import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Congruences
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Data.Nat.Choose.Basic

open scoped BigOperators

namespace LocalUniformity.SieveWeightSpec

abbrev Rows (m d : ℕ) := Fin m → Fin d → ℤ

/-- Nonzero rows, with a nonzero two-column minor for each distinct pair.
The latter is the rank-two test over ℚ for two nonproportional rows. -/
def RowHypotheses {m d : ℕ} (A : Rows m d) : Prop :=
  (∀ i, ∃ j, A i j ≠ 0) ∧
    ∀ i k, i ≠ k → ∃ j l, A i j * A k l - A i l * A k j ≠ 0

def affineValue {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (z : Fin d → ℤ) (i : Fin m) : ℤ :=
  t i + ∑ j, A i j * z j

def affineProduct {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (z : Fin d → ℤ) : ℤ :=
  ∏ i, affineValue A t z i

/-- Residue probability of the divisibility event. -/
noncomputable def residueDensity {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (a : ℕ) : ℝ := by
  classical
  by_cases h : a = 0
  · exact 0
  · letI : NeZero a := ⟨h⟩
    exact finiteAverage Finset.univ fun z : Fin d → ZMod a =>
      if (∏ i : Fin m, ((t i : ZMod a) + ∑ j, (A i j : ZMod a) * z j)) = 0
      then 1 else 0

noncomputable def alpha {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ) :
    ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (residueDensity A t)

noncomputable def g {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ) :
    ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun q => residueDensity A t q / (1 - residueDensity A t q)

def sievePrimes (q₀ R : ℕ) : Finset ℕ :=
  (Finset.Ioc q₀ R).filter Nat.Prime

def primeProduct (q₀ R : ℕ) : ℕ :=
  ∏ q ∈ sievePrimes q₀ R, q

def sieveDivisors (q₀ R : ℕ) : Finset ℕ :=
  (primeProduct q₀ R).divisors.filter (· ≤ R)

noncomputable def G {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ) (q₀ R : ℕ) : ℝ :=
  ∑ a ∈ sieveDivisors q₀ R, g A t a

noncomputable def boxAverage (S d : ℕ) (f : (Fin d → ℤ) → ℝ) : ℝ :=
  finiteAverage Finset.univ fun z : Fin d → Fin S => f (fun j => (z j : ℕ))

noncomputable def boxDensity {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (S a : ℕ) : ℝ :=
  boxAverage S d fun z => if (a : ℤ) ∣ affineProduct A t z then 1 else 0

noncomputable def sieveSquare {m d : ℕ} (A : Rows m d) (t : Fin m → ℤ)
    (q₀ R : ℕ) (ρ : ℕ → ℝ) (z : Fin d → ℤ) : ℝ :=
  (∑ b ∈ sieveDivisors q₀ R, if (b : ℤ) ∣ affineProduct A t z then ρ b else 0) ^ 2

def primeDensitiesStatement : Prop :=
  ∀ (m d : ℕ) (A : Rows m d), RowHypotheses A →
    ∃ q₀ : ℕ, 2 * m < q₀ ∧
      ∀ (t : Fin m → ℤ) (q : ℕ), q.Prime → q₀ < q →
        (m : ℝ) / q - (Nat.choose m 2 : ℝ) / (q : ℝ)^2 ≤ residueDensity A t q ∧
        residueDensity A t q ≤ (m : ℝ) / q ∧
        (0 < m → 0 < residueDensity A t q)

def squarefreeDensityStatement : Prop :=
  ∀ (m d : ℕ) (A : Rows m d) (t : Fin m → ℤ) (a : ℕ), Squarefree a →
    residueDensity A t a = alpha A t a

def boxDensityStatement : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) (A : Rows m d) (t : Fin m → ℤ) (S a : ℕ), 0 < S → 0 < a →
      |boxDensity A t S a - residueDensity A t a| ≤ C * (a : ℝ) / S

/-- The main term and box error of the Selberg weights with a cutoff at R.
The cutoff for excluded primes is fixed by the rows before choosing translations. -/
def sieveWeightsStatement : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (m : ℕ) (A : Rows m d), RowHypotheses A →
      ∃ q₀ : ℕ, 2 * m < q₀ ∧
        (∀ (t : Fin m → ℤ) (q : ℕ), q.Prime → q₀ < q →
          (m : ℝ) / q - (Nat.choose m 2 : ℝ) / (q : ℝ)^2 ≤ residueDensity A t q ∧
          residueDensity A t q ≤ (m : ℝ) / q ∧
          (0 < m → 0 < residueDensity A t q)) ∧
        ∀ (t : Fin m → ℤ) (R : ℕ), 0 < R →
          0 < G A t q₀ R ∧
          ∃ ρ : ℕ → ℝ, ρ 1 = 1 ∧
            (∀ b, b ∉ sieveDivisors q₀ R → ρ b = 0) ∧
            (∀ b, |ρ b| ≤ (b : ℝ)) ∧
            (∑ b ∈ sieveDivisors q₀ R, ∑ c ∈ sieveDivisors q₀ R,
              ρ b * ρ c * alpha A t (b.lcm c)) = (G A t q₀ R)⁻¹ ∧
            ∀ S : ℕ, 0 < S →
              |boxAverage S d (sieveSquare A t q₀ R ρ) - (G A t q₀ R)⁻¹| ≤
                C * (R : ℝ)^6 / S

end LocalUniformity.SieveWeightSpec
