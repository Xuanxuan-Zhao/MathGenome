import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Operator-norm completeness and the Neumann series in Appendix A. -/

namespace OrdinaryV89.ApNeumann.Specs

universe u

/-- The bounded endomorphisms of a complex Hilbert space are complete in operator norm. -/
def OperatorComplete : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    CompleteSpace (H →L[ℂ] H)

/-- The norm limit of the series of powers is a two-sided inverse. Subtracting the
sum of the first `n` powers gives the tail beginning at `n`. -/
def NeumannSeries : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (c : ℝ), ‖A‖ ≤ c → c < 1 →
      ∃ S : H →L[ℂ] H,
        HasSum (fun j : ℕ => A ^ j) S ∧
        (1 - A) * S = 1 ∧ S * (1 - A) = 1 ∧
        ∀ n : ℕ, ‖S - ∑ j ∈ Finset.range n, A ^ j‖ ≤ c ^ n / (1 - c)

end OrdinaryV89.ApNeumann.Specs
