import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferStart
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Last

open Filter LocalUniformity

namespace OrdinaryV89.TransferIterationSpec

/-- A scheduled weighted start yields a terminal correlation in the same fixed
test hull, at the original proportional window ratio. The terminal data use
the adopted strip width and the full weights of both terminal prime bands. -/
def terminalBiasStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
    ∀ (T : TerminalParameters), TransferDataSpec.IsAdmissible T →
      SchedSpec.fixedExponents T.b₁ T.B₁ T.b₂ T.B T.aStar →
    ∀ (X H : ℕ → ℝ) (m : ℕ → ℕ) (t : ℕ → ℕ → ℝ),
      SchedSpec.scheduledAlong X H m t →
    ∀ (r α : ℕ → ArithmeticSequence) (a₀ : ℕ → DownSpec.Representative)
      (η : ℝ), 0 < η →
      (∀ᶠ j in atTop, DilSpec.DilationHypotheses T.B (X j) (r j) (α j)) →
      (∀ᶠ j in atTop,
        let θ := StartSpec.stageLength (t j 0) / X j
        let bands := SchedSpec.band T.b₁ T.B₁ T.b₂ T.B T.aStar (X j) (m j) (t j)
        DownSpec.isUnitTest F θ (X j) 1 1 1 3 (a₀ j) ∧
        η ≤ ‖BinStepSpec.correlation θ
          (SchedSpec.productWeight bands (Finset.range (m j + 2))) (r j) (a₀ j)‖) →
      ∃ (Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ),
        TransferDataSpec.IsTerminalData atTop T X Y h P ν ∧
        ∀ᶠ j in atTop,
          h j = (StartSpec.stageLength (t j 0) / X j) * Y j ∧
          TransferDataSpec.L (X j) ^ TransferDataSpec.K T ≤ h j ∧
          LastSpec.TerminalBias F T (X j) (Y j) (h j) (P j) (ν j) (r j)
            (TransferDataSpec.tStar (X j))

end OrdinaryV89.TransferIterationSpec
