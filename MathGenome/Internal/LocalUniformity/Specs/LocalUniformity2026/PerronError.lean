import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Cofactor
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gshort

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.PerronErrorSpec

open TerminalDataSpec

noncomputable section

/-- The innermost twisted sum in the modulus decomposition on a piece. -/
def pieceSum (t : TerminalParameters) (X P : ℝ) (ν : ℕ → ℝ)
    (r : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (d : ℕ) (τ x l : ℝ) : ℂ :=
  ∑ n ∈ (initialSegment ⌊(x + l) / (d : ℝ)⌋₊).filter
      (fun n : ℕ => x / (d : ℝ) < (n : ℝ)),
    r n * characterTwist χ τ n * (coprimeW t X P ν Q n : ℂ)

/-- The integral over the original, unshifted exceptional set. -/
def retainedIntegral (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q]
    (χ : DirichletCharacter ℂ Q) (d : ℕ) (τ x l : ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ)) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ)))⁻¹ *
    ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a χ,
        primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
        primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
        cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v *
        GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ)

def pieceSumType := type_of% @pieceSum
def retainedIntegralType := type_of% @retainedIntegral

def retainedFormulaStatement : Prop :=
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
      ∀ τ : ℝ, |τ| ≤ (Y j) ^ t.C₁ →
      let l := pieceLength t (X j) (h j)
      ∃ E : ℝ → ℂ,
        IntegrableOn (fun x => ‖E x‖ ^ 2) (Set.Icc (Y j) (5 * Y j / 2)) ∧
        (∀ x ∈ Set.Icc (Y j) (5 * Y j / 2),
          pieceSum t (X j) (P j) (ν j) (r j) χ d τ x l =
            retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ x l + E x) ∧
        (∫ x in Set.Icc (Y j) (5 * Y j / 2), ‖E x‖ ^ 2)
          ≤ K * Y j * l ^ 2 * SpScaleSpec.L (X j) ^ (-G₀ t.C)

end
end LocalUniformity.PerronErrorSpec
