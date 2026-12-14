import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

namespace LocalUniformity

noncomputable section

/-- All primes in the real interval `(lower, upper]`. -/
def completePrimeBand (lower upper : ℝ) : Finset ℕ :=
  (primesUpTo upper).filter fun p => lower < (p : ℝ)

def harmonicMass (band : Finset ℕ) : ℝ :=
  ∑ p ∈ band, (1 : ℝ) / p

/-- The mass of a label in the band. Only values indexed by the band enter the law. -/
def harmonicLaw (band : Finset ℕ) (p : ℕ) : ℝ :=
  1 / ((p : ℝ) * harmonicMass band)

/-- The normalized divisor count on a prime band. -/
def bandWeight (band : Finset ℕ) (n : ℕ) : ℝ :=
  (harmonicMass band)⁻¹ * ∑ p ∈ band, if p ∣ n then 1 else 0

/-- The divisor weight for independent draws with law `ν` on `band`.
The finite sample space consists of ordered tuples, with repetitions allowed. -/
def primeDrawWeight (band : Finset ℕ) (ν : ℕ → ℝ) (s n : ℕ) : ℝ :=
  weightedAverage (Fintype.piFinset fun _ : Fin s => band)
    (fun ps => ∏ i, ν (ps i))
    (fun ps => if (∏ i, ps i) ∣ n then ((∏ i, ps i : ℕ) : ℝ) else 0)

namespace BandsSpec

def completePrimeBandType := ℝ → ℝ → Finset ℕ
def harmonicMassType := Finset ℕ → ℝ
def harmonicLawType := Finset ℕ → ℕ → ℝ
def bandWeightType := Finset ℕ → ℕ → ℝ
def primeDrawWeightType := Finset ℕ → (ℕ → ℝ) → ℕ → ℕ → ℝ

def memCompletePrimeBandStatement : Prop :=
  ∀ (lower upper : ℝ) (p : ℕ),
    p ∈ completePrimeBand lower upper ↔ p.Prime ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper

def harmonicMassPosStatement : Prop :=
  ∀ (band : Finset ℕ), band.Nonempty → (∀ p ∈ band, p.Prime) → 0 < harmonicMass band

def harmonicLawProbabilityStatement : Prop :=
  ∀ (band : Finset ℕ), band.Nonempty → (∀ p ∈ band, p.Prime) →
    IsProbabilityWeight band (harmonicLaw band)

def primeDrawWeightOneStatement : Prop :=
  ∀ (band : Finset ℕ) (ν : ℕ → ℝ) (n : ℕ),
    primeDrawWeight band ν 1 n = ∑ p ∈ band, ν p * (if p ∣ n then (p : ℝ) else 0)

def primeDrawWeightTwoStatement : Prop :=
  ∀ (band : Finset ℕ) (ν : ℕ → ℝ) (n : ℕ),
    primeDrawWeight band ν 2 n =
      ∑ p ∈ band, ∑ q ∈ band, (ν p * ν q) * (if p * q ∣ n then ((p * q : ℕ) : ℝ) else 0)

def primeDrawWeightTwoSplitStatement : Prop :=
  ∀ (band : Finset ℕ) (ν : ℕ → ℝ) (n : ℕ),
    (∀ p ∈ band, p.Prime) →
    primeDrawWeight band ν 2 n =
      (∑ p ∈ band, (ν p * (p : ℝ)) ^ 2 * (if p ^ 2 ∣ n then 1 else 0)) +
      (∑ p ∈ band, ∑ q ∈ band.erase p, (ν p * (p : ℝ)) * (ν q * (q : ℝ)) *
        (if p ∣ n ∧ q ∣ n then 1 else 0))

def bandWeightEqPrimeDrawWeightStatement : Prop :=
  ∀ (band : Finset ℕ) (n : ℕ), band.Nonempty → (∀ p ∈ band, p.Prime) →
    bandWeight band n = primeDrawWeight band (harmonicLaw band) 1 n

def primeDrawWeightCoprimeDilationStatement : Prop :=
  ∀ (band : Finset ℕ) (ν : ℕ → ℝ) (s d n : ℕ),
    (∀ p ∈ band, p.Coprime d) → primeDrawWeight band ν s (d * n) = primeDrawWeight band ν s n

def bandWeightCoprimeDilationStatement : Prop :=
  ∀ (band : Finset ℕ) (d n : ℕ),
    (∀ p ∈ band, p.Coprime d) → bandWeight band (d * n) = bandWeight band n

def disjointPrimeProductCoprimeStatement : Prop :=
  ∀ (band other : Finset ℕ) (s : ℕ) (qs : Fin s → ℕ),
    Disjoint band other → (∀ p ∈ band, p.Prime) → (∀ q ∈ other, q.Prime) →
    (∀ i, qs i ∈ other) → ∀ p ∈ band, p.Coprime (∏ i, qs i)

end BandsSpec
end
end LocalUniformity
