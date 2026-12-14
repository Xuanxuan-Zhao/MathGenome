import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TerminalData

open Filter
open scoped BigOperators

namespace LocalUniformity.CofactorSpec

open TerminalDataSpec

noncomputable section

/-- Coefficients of the product with a single prime block. -/
def primeCofactorCoeff (S I : Finset ℕ) (a b : ArithmeticSequence) (n : ℕ) : ℂ :=
  ∑ p ∈ S, if p ∣ n ∧ n / p ∈ I then a p * b (n / p) else 0

/-- The untwisted coefficients of the cofactor polynomial. -/
def cofactorCoeff (t : TerminalParameters) (P : ℝ) (ν : ℕ → ℝ)
    (Q : ℕ) (r : ArithmeticSequence) (m : ℕ) : ℂ :=
  r m * (coprimeW₀ t P ν Q m : ℂ)

def secondCoeff (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (d Q : ℕ) (r a : ArithmeticSequence) (k₁ k₂ n : ℕ) : ℂ :=
  primeCofactorCoeff (blockBand t X 1 ((2 : ℝ) ^ k₂))
    (cofactorInterval (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d)
    a (cofactorCoeff t P ν Q r) n

def blockPairCoeff (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (d Q : ℕ) (r a : ArithmeticSequence) (k₁ k₂ n : ℕ) : ℂ :=
  primeCofactorCoeff (blockBand t X 0 ((2 : ℝ) ^ k₁))
    (initialSegment ⌊8 * Y / ((d : ℝ) * (2 : ℝ) ^ k₁)⌋₊)
    a (secondCoeff t X Y P ν d Q r a k₁ k₂) n

/-- The coefficient before the common character twist, which distributes over
the prime factors and the cofactor. -/
def recombinedCoeff (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (d Q : ℕ) (r a : ArithmeticSequence) (n : ℕ) : ℂ :=
  ((mass t X 0 : ℂ) * (mass t X 1 : ℂ))⁻¹ *
    ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      blockPairCoeff t X Y P ν d Q r a k₁ k₂ n

def cofactorBoundStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    0 < κ →
    (∀ D : ℝ, 1 ≤ D → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ j in atTop, DilSpec.LongTwistBound t.A t.C D κ K (X j) (r j)) →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
      ∀ (χ : DirichletCharacter ℂ Q) (d : ℕ),
        IsSupportedOnModulus Q d → (d : ℝ) ≤ SpScaleSpec.L (X j) →
      ∀ k₁ ∈ dyadicBlocks t (X j) 0, ∀ k₂ ∈ dyadicBlocks t (X j) 1,
      ∀ v : ℝ, |v| ≤ (Y j) ^ (t.C₁ + 3) →
        ‖cofactorPolynomial t (P j) (ν j)
            (cofactorScale (Y j) ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v‖ ≤
          K * SpScaleSpec.L (X j) ^ (-κ)

def recombinationStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    ∀ᶠ j in atTop, ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
      ∀ (χ : DirichletCharacter ℂ Q) (d : ℕ),
        IsSupportedOnModulus Q d → (d : ℝ) ≤ SpScaleSpec.L (X j) →
      let C := recombinedCoeff t (X j) (Y j) (P j) (ν j) d Q (r j) (a j)
      let Yd := Y j / (d : ℝ)
      (∀ v : ℝ,
        ((mass t (X j) 0 : ℂ) * (mass t (X j) 1 : ℂ))⁻¹ *
          (∑ k₁ ∈ dyadicBlocks t (X j) 0, ∑ k₂ ∈ dyadicBlocks t (X j) 1,
            primePolynomial t (X j) 0 ((2 : ℝ) ^ k₁) (a j) χ v *
            primePolynomial t (X j) 1 ((2 : ℝ) ^ k₂) (a j) χ v *
            cofactorPolynomial t (P j) (ν j)
              (cofactorScale (Y j) ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v) =
          ∑ n ∈ initialSegment ⌊16 * Yd⌋₊, C n * characterTwist χ (-v) n / (n : ℂ)) ∧
      (∀ n : ℕ, (n : ℝ) ∈ Set.Icc Yd (3 * Yd) →
        C n * characterSequence χ n =
          r j n * characterSequence χ n * (coprimeW t (X j) (P j) (ν j) Q n : ℂ)) ∧
      (∀ n : ℕ, ‖C n * characterSequence χ n‖ ≤ W t (X j) (P j) (ν j) n) ∧
      (∀ n : ℕ, C n * characterSequence χ n ≠ 0 →
        (n : ℝ) ∈ Set.Icc (Yd / 8) (16 * Yd))

def secondMajorantStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    ∀ᶠ j in atTop, ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
      ∀ (χ : DirichletCharacter ℂ Q) (d : ℕ),
        IsSupportedOnModulus Q d → (d : ℝ) ≤ SpScaleSpec.L (X j) →
      ∀ k₁ ∈ dyadicBlocks t (X j) 0, ∀ k₂ ∈ dyadicBlocks t (X j) 1,
      let C := secondCoeff t (X j) (Y j) (P j) (ν j) d Q (r j) (a j) k₁ k₂
      let Y' := Y j / ((d : ℝ) * (2 : ℝ) ^ k₁)
      (∀ v : ℝ,
        primePolynomial t (X j) 1 ((2 : ℝ) ^ k₂) (a j) χ v *
          cofactorPolynomial t (P j) (ν j)
            (cofactorScale (Y j) ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v =
          ∑ n ∈ initialSegment ⌊8 * Y'⌋₊, C n * characterTwist χ (-v) n / (n : ℂ)) ∧
      (∀ n : ℕ, ‖C n * characterSequence χ n‖ ≤
        mass t (X j) 1 * W₀ t (P j) (ν j) n * bandMark t (X j) 1 n) ∧
      (∀ n : ℕ, C n * characterSequence χ n ≠ 0 → (n : ℝ) ∈ Set.Icc (Y' / 8) (8 * Y'))

end
end LocalUniformity.CofactorSpec
