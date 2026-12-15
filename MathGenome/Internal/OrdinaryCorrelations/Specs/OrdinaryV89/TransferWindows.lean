import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferIteration
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CommonSpectrum

open Filter LocalUniformity

namespace OrdinaryV89.TransferWindowsSpec

noncomputable section

/-- Persistent local bias gives terminal windows with a common spectrum. The
terminal height budget has one more power than the spectrum's frequency bound. -/
def spectralWindowsStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
    ∀ (η₀ : ℝ), 0 < η₀ →
    ∃ (T : TerminalParameters) (C C₁ : ℕ),
      TransferDataSpec.IsAdmissible T ∧ T.C = (C : ℝ) ∧ T.C₁ = (C₁ : ℝ) + 1 ∧
      T.bGraph + 2 ≤ T.b₁ ∧
      ∀ (X H : ℕ → ℝ) (r : ℕ → ArithmeticSequence),
        TransferDataSpec.TransferAdmissible X H →
        TransferDataSpec.DilationAlong T.B X r →
        (∀ᶠ j in atTop, η₀ * X j * H j ≤ AtomSpec.localUniformity F (r j) (X j) (H j)) →
        ∃ (Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (α : ℕ → ArithmeticSequence),
          TransferDataSpec.IsTerminalData atTop T X Y h P ν ∧
          (∀ᶠ j in atTop, TerminalDataSpec.IsRemainder T (X j) (r j) (α j) ∧
            TransferDataSpec.L (X j) ^ TransferDataSpec.K T ≤ h j) ∧
          ∃ (c lo hi lengthLo lengthHi error : ℝ),
            0 < c ∧ 0 < lo ∧ lo ≤ hi ∧ 0 < lengthLo ∧ lengthLo ≤ lengthHi ∧ 0 < error ∧
            ∃ᶠ j in atTop,
              CommonSpectrumSpec.HasCommonSpectrum (X j) (Y j) (h j)
                (TransferDataSpec.spectralEnvelope c (X j)) lo hi lengthLo lengthHi error C C₁
                (TransferDataSpec.W T (X j) (P j) (ν j)) (r j)

end

end OrdinaryV89.TransferWindowsSpec
