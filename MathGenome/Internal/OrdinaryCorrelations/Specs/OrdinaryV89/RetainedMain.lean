import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BandMass
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CofactorBound
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.DisjointError

open Filter LocalUniformity MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.RetainedMainSpec

open TransferDataSpec (L IsTerminalData LongTwistBound dyadicBlocks mass
  primePolynomial exceptionalFrequencies)
open TerminalDataSpec (IsCommonSpectrum IsPieceSpectrum IsRemainder pieceLength
  cofactorPolynomial cofactorScale)

/-- The retained integral at the adopted exceptional set, with an arbitrary
frequency kernel. In the piece expansion the kernel is the short Perron kernel. -/
noncomputable def retainedIntegral (t : TerminalParameters) (X Y P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (d : ℕ) (H : ℝ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * ((mass t X 0 : ℂ) * (mass t X 1 : ℂ)))⁻¹ *
    ∑ k₁ ∈ dyadicBlocks t X 0, ∑ k₂ ∈ dyadicBlocks t X 1,
      ∫ v in exceptionalFrequencies t X Y a χ,
        primePolynomial t X 0 ((2 : ℝ) ^ k₁) a χ v *
        primePolynomial t X 1 ((2 : ℝ) ^ k₂) a χ v *
        cofactorPolynomial t P ν (cofactorScale Y ((2 : ℝ) ^ k₁) ((2 : ℝ) ^ k₂))
          d r χ v * H v

/-- The retained part of the modulus split on one piece, with one fixed saving
and a constant uniform over moduli, common spectra, coefficient tables and starts. -/
noncomputable def retainedBoundStatement : Prop :=
  open Classical in
  letI := fun (Q : ℕ) [NeZero Q] => Fintype.ofFinite (DirichletCharacter ℂ Q)
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    0 < κ →
    (∀ D : ℝ, 1 ≤ D → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ j in atTop, LongTwistBound t.A t.C D κ K (X j) (r j)) →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum t (X j) (Y j) Q Ω →
      ∀ (c : ZMod Q → ℝ → ℂ), IsPieceSpectrum Ω c →
      let l := pieceLength t (X j) (h j)
      ∀ x ∈ Set.Icc (Y j) (2 * Y j),
        ‖∑ d ∈ DisjointErrorSpec.smallDivisors (L (X j)) Q,
          ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
            DilSpec.dilationCoefficient (a j) d * archimedeanTwist τ d *
              PiecesSpec.coefficient c d χ τ *
              retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d
                (fun v => GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ))‖ ≤
          K * l * L (X j) ^ (-κ) * ∑ d ∈ initialSegment ⌊L (X j)⌋₊, (d : ℝ)⁻¹

end OrdinaryV89.RetainedMainSpec
