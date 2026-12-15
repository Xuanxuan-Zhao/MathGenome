import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PerronError
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.DisjointError

open Filter Set LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.PerronDisjointSpec

open TerminalDataSpec (IsRemainder IsCommonSpectrum pieceLength)
open TransferDataSpec (IsTerminalData L)
open OrdinaryV89.PerronErrorSpec (pieceSum retainedIntegral)
open DisjointErrorSpec (smallDivisors DisjointPieces LongHypotheses)

noncomputable section

/-- The absolute Perron errors summed over disjoint pieces in one dyadic
range and the divisors, characters and frequencies of a common spectrum. -/
def totalErrorStatement : Prop :=
  open Classical in
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    LongHypotheses t X r κ →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum t (X j) (Y j) Q Ω →
      let l := pieceLength t (X j) (h j)
      ∀ (m : ℕ) (x : Fin m → ℝ), DisjointPieces (Y j) l x →
        (∑ i, ∑ d ∈ smallDivisors (L (X j)) Q,
          ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
            ‖pieceSum t (X j) (P j) (ν j) (r j) χ d τ (x i) l -
              retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ (x i) l‖) ≤
          K * Y j * L (X j) ^ (-1 : ℝ)

end
end OrdinaryV89.PerronDisjointSpec
