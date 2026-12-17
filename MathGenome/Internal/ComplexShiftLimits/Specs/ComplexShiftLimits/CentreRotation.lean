import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues

open Filter
open scoped Topology

namespace ComplexShiftLimits.CentreRotationSpec

/-- The centre changes by a vanishing amount uniformly over each fixed
multiplicative window of cutoffs. -/
def centreRotationUniformStatement : Prop :=
  ∀ w : ShiftSpec.Phase, ResidueSpec.AdmissiblePhase w →
    ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → (M : ℝ) ≤ A * (N : ℝ) →
        dist (ResidueSpec.centreRotation w M / ResidueSpec.centreRotation w N) 1 < ε

/-- Every circle point is a subsequential limit of the centre with a
fixed nonzero Archimedean twist. -/
def twistedCentreClusterStatement : Prop :=
  ∀ w : ShiftSpec.Phase, ResidueSpec.AdmissiblePhase w → ∀ t : ℝ, t ≠ 0 →
    ShiftSpec.cutoffClusterSet
      (fun N => ResidueSpec.centreRotation w (N : ℕ) * ShiftSpec.twist t (N : ℕ)) =
      (Set.univ : Set Circle)

/-- Square summability of the prime angles need not give a limiting centre. -/
def existsNonconvergentCentreStatement : Prop :=
  ∃ w : ShiftSpec.Phase, ResidueSpec.AdmissiblePhase w ∧
    ¬ ∃ z : Circle, Tendsto (ResidueSpec.centreRotation w) atTop (𝓝 z)

end ComplexShiftLimits.CentreRotationSpec
