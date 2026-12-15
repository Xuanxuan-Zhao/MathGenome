import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CofactorBound
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PerronError
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gshort

open Filter MeasureTheory LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.PerronErrorSpec

open TerminalDataSpec hiding IsTerminalData exceptionalFrequencies
open TransferDataSpec (IsTerminalData exceptionalFrequencies)

noncomputable section

/-- The inner sum after the modulus split, with its half-open real endpoints. -/
abbrev pieceSum := @LocalUniformity.PerronErrorSpec.pieceSum

/-- The integral over the adopted exceptional set, with the twist in the kernel. -/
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
end OrdinaryV89.PerronErrorSpec
