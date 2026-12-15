import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cofactor

open Filter LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.CofactorBoundSpec

open TransferDataSpec (L IsTerminalData DilationAlong LongTwistBound LongCriterion
  dyadicBlocks mass primePolynomial W W₀ bandMark)
open TerminalDataSpec (IsModulus IsSupportedOnModulus cofactorPolynomial cofactorScale
  coprimeW)
open CofactorSpec (recombinedCoeff secondCoeff)

noncomputable section

/-- The estimate for the cofactor at (Z=Y/(U_1U_2)), uniform in all block
pairs, moduli, characters, supported divisors, and frequencies in range. -/
def CofactorSaving (t : TerminalParameters) (X Y P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
    (r : ℕ → ArithmeticSequence) (κ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
    ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
    ∀ (χ : DirichletCharacter ℂ Q) (d : ℕ),
      IsSupportedOnModulus Q d → (d : ℝ) ≤ L (X j) →
    ∀ k₁ ∈ dyadicBlocks t (X j) 0, ∀ k₂ ∈ dyadicBlocks t (X j) 1,
    ∀ v : ℝ, |v| ≤ (Y j) ^ (t.C₁ + 3) →
      ‖cofactorPolynomial t (P j) (ν j)
          (cofactorScale (Y j) ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v‖ ≤
        K * L (X j) ^ (-κ)

/-- A fixed saving in the long criterion gives the same saving in the
cofactor estimate of LU §10.3. -/
def cofactorBoundStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
    (r : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    DilationAlong t.B X r →
    0 < κ →
    (∀ D : ℝ, 1 ≤ D → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ j in atTop, LongTwistBound t.A t.C D κ K (X j) (r j)) →
    CofactorSaving t X Y P ν r κ

def cofactorBoundOfLongCriterionStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
    (r : ℕ → ArithmeticSequence),
    IsTerminalData atTop t X Y h P ν →
    DilationAlong t.B X r →
    LongCriterion t.A t.C X r →
    ∃ κ : ℝ, 0 < κ ∧ CofactorSaving t X Y P ν r κ

/-- The recombined polynomial has the original twisted coefficients on
`[Y/d, 3Y/d]`, with majorant `W` and support in `[Y/(8d), 16Y/d]`. -/
def recombinationStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
    (r a : ℕ → ArithmeticSequence),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, DilSpec.DilationHypotheses t.B (X j) (r j) (a j)) →
    ∀ᶠ j in atTop, ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
    ∀ (χ : DirichletCharacter ℂ Q) (d : ℕ),
      IsSupportedOnModulus Q d → (d : ℝ) ≤ L (X j) →
    let Yd := Y j / (d : ℝ)
    let c := recombinedCoeff t (X j) (Y j) (P j) (ν j) d Q (r j) (a j)
    (∀ v : ℝ,
      ((mass t (X j) 0 : ℂ) * (mass t (X j) 1 : ℂ))⁻¹ *
        (∑ k₁ ∈ dyadicBlocks t (X j) 0, ∑ k₂ ∈ dyadicBlocks t (X j) 1,
          primePolynomial t (X j) 0 ((2 : ℝ) ^ k₁) (a j) χ v *
          primePolynomial t (X j) 1 ((2 : ℝ) ^ k₂) (a j) χ v *
          cofactorPolynomial t (P j) (ν j)
            (cofactorScale (Y j) ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v) =
        ∑ n ∈ initialSegment ⌊16 * Yd⌋₊, c n * characterTwist χ (-v) n / (n : ℂ)) ∧
    (∀ n : ℕ, (n : ℝ) ∈ Set.Icc Yd (3 * Yd) →
      c n * characterSequence χ n =
        r j n * characterSequence χ n * (coprimeW t (X j) (P j) (ν j) Q n : ℂ)) ∧
    (∀ n : ℕ, ‖c n * characterSequence χ n‖ ≤ W t (X j) (P j) (ν j) n) ∧
    (∀ n : ℕ, c n * characterSequence χ n ≠ 0 →
      (n : ℝ) ∈ Set.Icc (Yd / 8) (16 * Yd))

/-- At scale `Y/(d U₁)`, the coefficients of `A₂ B` are bounded in
absolute value by `M₂ W₀ V₂`. -/
def secondMajorantStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
    (r a : ℕ → ArithmeticSequence),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, DilSpec.DilationHypotheses t.B (X j) (r j) (a j)) →
    ∀ᶠ j in atTop, ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
    ∀ (χ : DirichletCharacter ℂ Q) (d : ℕ),
      IsSupportedOnModulus Q d → (d : ℝ) ≤ L (X j) →
    ∀ k₁ ∈ dyadicBlocks t (X j) 0, ∀ k₂ ∈ dyadicBlocks t (X j) 1,
    let Y' := Y j / ((d : ℝ) * (2 : ℝ) ^ k₁)
    let c := secondCoeff t (X j) (Y j) (P j) (ν j) d Q (r j) (a j) k₁ k₂
    (∀ v : ℝ,
      primePolynomial t (X j) 1 ((2 : ℝ) ^ k₂) (a j) χ v *
        cofactorPolynomial t (P j) (ν j)
          (cofactorScale (Y j) ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂)) d (r j) χ v =
      ∑ n ∈ initialSegment ⌊8 * Y'⌋₊, c n * characterTwist χ (-v) n / (n : ℂ)) ∧
    (∀ n : ℕ, ‖c n * characterSequence χ n‖ ≤
      mass t (X j) 1 * W₀ t (P j) (ν j) n * bandMark t (X j) 1 n) ∧
    (∀ n : ℕ, c n * characterSequence χ n ≠ 0 →
      (n : ℝ) ∈ Set.Icc (Y' / 8) (8 * Y'))

end
end OrdinaryV89.CofactorBoundSpec
