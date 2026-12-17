import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Lattice
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.LatticeApproximationSpec

open ShiftSpec LatticeSpec NoiseSpec ResidueSpec

/-- The phase obtained by evaluating an integer character on a fixed phase tuple. -/
noncomputable def phaseMonomial {s : ℕ} (f : Fin s → Phase) (v : ExponentVector s) :
    Phase :=
  ∏ i, f i ^ v i

abbrev phaseMonomialType := type_of% @phaseMonomial

/-- On one further subsequence all lattice characters have fixed primitive
approximants with additive frequencies of a common polynomial height. -/
def latticeApproximationStatement : Prop :=
  ∀ {s : ℕ} (f : Fin s → Phase) (N : ℕ → Positive) (μ : ProcessLaw (Torus s)),
    IsOrdinaryShiftLimitAlong (fun n i => f i (n : ℕ)) N μ →
    ∃ (σ : ℕ → ℕ) (D : ℕ) (τ : ℕ → (characterLattice μ →+ ℝ)),
      StrictMono σ ∧ 0 < D ∧
        ∀ v : characterLattice μ, ∃ (χ : ModelCharacter) (C K : ℝ),
          ∀ᶠ j in atTop,
            delta (N (σ j) : ℕ) (phaseMonomial f v)
                (characterStar χ * twist (τ j v)) ≤ C ∧
              |τ j v| ≤ K * ((N (σ j) : ℕ) : ℝ) ^ D

end ComplexShiftLimits.LatticeApproximationSpec
