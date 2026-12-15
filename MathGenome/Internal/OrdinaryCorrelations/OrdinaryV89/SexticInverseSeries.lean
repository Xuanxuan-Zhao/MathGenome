import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInverseSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdeals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSeries

namespace OrdinaryV89.SexticInverseSeries

open LocalUniformity.Eisenstein

noncomputable section

/-- The finite set of rational primes dividing six times the conductor. -/
def excludedPrimes {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) : Finset ℕ :=
  SexticInverseSeriesSpec.excludedPrimes ψ

@[simp] theorem mem_excludedPrimes {q p : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    p ∈ excludedPrimes ψ ↔ p.Prime ∧ p ∣ 6 * ψ.conductor :=
  Nat.mem_primeFactors_of_ne_zero (Nat.mul_ne_zero (by decide) ψ.conductor_ne_zero)

/-- All prime ideals above the excluded rational primes. -/
def excludedIdeals {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) : Set (Ideal Integer) :=
  SexticIdeals.coefficientExclusions ψ.conductor

theorem mem_excludedIdeals {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (P : Ideal Integer) :
    P ∈ excludedIdeals ψ ↔
      P ≠ ⊥ ∧ P.IsPrime ∧ ∃ p ∈ excludedPrimes ψ, (p : Integer) ∈ P := by
  change (P ≠ ⊥ ∧ P.IsPrime ∧ ∃ p : ℕ,
    p.Prime ∧ p ∣ 6 * ψ.conductor ∧ (p : Integer) ∈ P) ↔ _
  simp only [mem_excludedPrimes, and_assoc]

/-- The coefficient `u_k` of the starred ideal Möbius sum. -/
def mobiusCoefficient {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) (k : ℕ) : ℂ :=
  SexticInverseSeriesSpec.mobiusCoefficient ψ v k

/-- The series `U`. -/
def mobiusSeries {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (v : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (mobiusCoefficient ψ v)

@[simp] theorem coeff_mobiusSeries {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (v : ℝ) (k : ℕ) :
    PowerSeries.coeff k (mobiusSeries ψ v) = mobiusCoefficient ψ v k :=
  PowerSeries.coeff_mk _ _

/-- The formal Euler factor for a character at a rational prime. -/
def eulerFactor {q : ℕ} [NeZero q] (η : DirichletCharacter ℂ q)
    (v : ℝ) (p : ℕ) : PowerSeries ℂ :=
  SexticInverseSeriesSpec.eulerFactor η v p

/-- The series `C`, with one factor for each of the two character positions
at every excluded rational prime. -/
def correctionSeries {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) : PowerSeries ℂ :=
  letI : NeZero (q.lcm 3) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  let η := ψ.mul epsilonThree
  SexticSeries.characterSeries η v *
    ∏ p ∈ excludedPrimes ψ, eulerFactor ψ v p * eulerFactor η v p

end

end OrdinaryV89.SexticInverseSeries
