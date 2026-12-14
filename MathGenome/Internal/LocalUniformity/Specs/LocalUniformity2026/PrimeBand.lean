import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Data.Finset.Lattice.Fold

namespace LocalUniformity

/-- The full prime band `H < p ≤ 2 * H`. -/
def primeBand (H : ℕ) : Finset ℕ :=
  (Finset.Ioc H (2 * H)).filter Nat.Prime

/-- The cardinality of the prime band. -/
def primeBandCount (H : ℕ) : ℕ := (primeBand H).card

/-- The word length at scale `H` for the chosen multiple `C` of the slope. -/
def primeWordLength (C H : ℕ) : ℕ := C * H

/-- The fixed data for the prime-step word in Section 15. -/
def PrimeWordCoefficients {k : ℕ} (A : ℕ) (B : Fin k → ℕ) (C : ℕ) : Prop :=
  1 ≤ k ∧ 0 < A ∧ (∀ i, 0 < B i) ∧ Function.Injective B ∧
    A ∣ C ∧ A + 2 * Finset.univ.sup B ≤ C

/-- The integral scales allowed by the paper's prime-mass condition. -/
def PrimeBandAdmissible (H : ℕ) : Prop :=
  2 ≤ H ∧ Real.log 2 * (H : ℝ) / (2 * Real.log (H : ℝ)) ≤ (primeBandCount H : ℝ)

namespace PrimeBandSpec

def primesType := ℕ → Finset ℕ
def countType := ℕ → ℕ
def wordLengthType := ℕ → ℕ → ℕ
def validCoefficientsType := ∀ {k : ℕ}, ℕ → (Fin k → ℕ) → ℕ → Prop
def admissibleType := ℕ → Prop

def memPrimesStatement : Prop :=
  ∀ H p : ℕ, p ∈ primeBand H ↔ p.Prime ∧ H < p ∧ p ≤ 2 * H

def wordIndexMemStatement : Prop :=
  ∀ {k : ℕ} {A : ℕ} {B : Fin k → ℕ} {C H : ℕ},
    PrimeWordCoefficients A B C → 2 ≤ H →
    ∀ (i : Fin k) (j p : ℕ), j ∈ initialSegment H → p ∈ primeBand H →
      A * j + B i * p ∈ initialSegment (primeWordLength C H)

end PrimeBandSpec
end LocalUniformity
