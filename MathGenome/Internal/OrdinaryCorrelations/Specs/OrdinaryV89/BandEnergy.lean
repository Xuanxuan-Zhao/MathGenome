import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferData

open LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.BandEnergySpec

open TransferDataSpec

noncomputable section

/-- Coefficients obtained by removing the square root of the smooth prime weight
from the summands of the terminal polynomial. -/
def blockCoefficients (t : LocalUniformity.TerminalParameters) (X : ℝ) (i : Fin 2) (U : ℝ)
    (a : ArithmeticSequence) (p : ℕ) : ℂ :=
  if p ∈ blockBand t X i U then
    a p / ((p : ℂ) * (Real.sqrt (gramCutoff ((p : ℝ) / U) * Real.log p) : ℂ))
  else 0

def energy (t : LocalUniformity.TerminalParameters) (X : ℝ) (i : Fin 2) (a : ArithmeticSequence)
    {Q J : ℕ} [NeZero Q] (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ) : ℝ :=
  ∑ k ∈ dyadicBlocks t X i, Real.log ((2 : ℝ) ^ k) *
    ∑ j, ‖primePolynomial t X i ((2 : ℝ) ^ k) a (χ j) (v j)‖ ^ 2

def blockCoefficientNormStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (t : LocalUniformity.TerminalParameters) (X : ℝ) (i : Fin 2) (U : ℝ)
    (a : ArithmeticSequence), 2 ≤ U → TerminalDataSpec.PrimeCoefficientsBounded a →
    (∑ p ∈ primesUpTo (3 * U), ‖blockCoefficients t X i U a p‖ ^ 2) ≤
      C / (U * Real.log U ^ 2)

/-- A list indexed by `Fin J` enumerates the pairs `(χ,v)` in the union of
the per-character samples. Separation prevents repeated pairs. The constants
and the cutoff in `X` are uniform over the moving data. -/
def bandEnergyStatement : Prop :=
  ∀ t : LocalUniformity.TerminalParameters, IsAdmissible t → ∀ E : ℝ, 0 ≤ E →
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧
      ∀ X Y : ℝ, X₀ ≤ X → L X ^ (-E) ≤ Y / X → Y / X ≤ L X ^ E →
        ∀ (Q : ℕ) [NeZero Q], (Q : ℝ) ≤ L X ^ t.C →
          kernelLog Q (Y ^ (t.C₁ + 3)) ≤ C * L X ∧
          (∀ i : Fin 2,
            (∀ k ∈ dyadicBlocks t X i, primeMin t X / 2 ≤ (2 : ℝ) ^ k) ∧
            (∑ k ∈ dyadicBlocks t X i, (Real.log ((2 : ℝ) ^ k))⁻¹) ≤ C) ∧
          ∀ (a : ArithmeticSequence), TerminalDataSpec.PrimeCoefficientsBounded a →
            ∀ (J : ℕ) (χ : Fin J → DirichletCharacter ℂ Q) (v : Fin J → ℝ),
              (∀ j, v j ∈ exceptionalFrequencies t X Y a (χ j)) →
              (∀ j k, j ≠ k → χ j = χ k → 1 ≤ |v j - v k|) →
              (J : ℝ) * primeMin t X ^ (-2 * ν₀) ≤ energy t X 0 a χ v ∧
              ∀ i : Fin 2,
                energy t X i a χ v ≤ C * (1 + (J : ℝ) * L X * primeMin t X ^ (-8 * rho0)) ∧
                energy t X i a χ v ≤ C

end

end OrdinaryV89.BandEnergySpec
