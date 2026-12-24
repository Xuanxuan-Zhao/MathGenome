import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MInverseRadius

open Function
open scoped ENNReal

namespace Specs.YeChenExp.MRadiusStep

open Base Exp MInverseRadius

/-- Inverse radii are positive at every mark, including the initial point. -/
def truncatedInverseRadius_pos_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ (j : ℕ) (x : ℂ), 0 < truncatedInverseRadius c j x

/-- At time zero the radius cap is attained by the identity branch. -/
def truncatedInverseRadius_zero_type : Prop :=
  ∀ (c x : ℂ), truncatedInverseRadius c 0 x = 1

/-- Marked inverse branches agree on the common disk of definition. -/
def markedInverseBranch_eqOn_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {j : ℕ} {x : ℂ} {r t : ℝ} {g h : ℂ → ℂ},
    IsMarkedInverseBranch c j x r g → IsMarkedInverseBranch c j x t h →
    Set.EqOn g h (disk ((f c)^[j] x) (min r t))

/-- The marked branches glue on the open disk of the full capped radius. -/
def exists_markedInverseBranch_truncatedInverseRadius_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ (j : ℕ) (x : ℂ),
    ∃ g, IsMarkedInverseBranch c j x (truncatedInverseRadius c j x).toReal g

/-- The constant is uniform in the iterate and starting point for bounded marks. -/
def truncatedInverseRadius_step_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ M : ℝ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (j : ℕ) (x : ℂ), ‖(f c)^[j] x‖ ≤ M →
      truncatedInverseRadius c (j + 1) x ≤ ENNReal.ofReal C * truncatedInverseRadius c j x

end Specs.YeChenExp.MRadiusStep
