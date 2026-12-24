import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtOppData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

noncomputable section

namespace YeChenII.RtEarliestSpec

open DiskSpec (UnitPhase PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)
open CoefficientSpec (SphereCoefficient)
open DegreeDefsSpec (criticalSet)
open RtOppDataSpec

/-- The bounded positive multiplier for the balanced opposite step. -/
def balanced_step_approximation_type : Prop :=
  ∀ (a b₁ : ℝ), 0 < a → a ≤ b₁ → b₁ ≤ 2 * a →
    ∃ m k : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 4 / oppositeReturnGamma + 1 ∧
      |(m : ℝ) * (b₁ / a) - k| ≤ oppositeReturnGamma / 4

/-- A near-identity positive return on the once-trimmed rectangle, univalent
prefixes with critical-point omission on the twice-trimmed rectangle, and the
least positive time satisfying the closed-disk test at zero. The smallness
cutoff is uniform over the admissible data. -/
def earliest_opposite_return_type : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ {d : ℕ} (f : Rat d) (μ : SphereCoefficient Set.univ) (ν : UnitPhase)
      (I : OppositeInitialData) (A : OppositeChoice) (s : ℕ) (b₁ : ℝ),
      IsOppositeInitialData f μ ν I → IsOppositeChoice f I A →
      I.a₀ ≤ δ → 0 < s → A.a ≤ b₁ → b₁ ≤ 2 * A.a →
      let r := Real.sqrt A.a
      let U := oppositeChartDomain I A
      let P := oppositeChart I A
      ChartPowerNearTranslation f s U P (oppositeRectangle A (-(A.b + r)))
        (-(A.sign * b₁ : ℝ) : ℂ) (2 * A.a ^ 6) →
      ∃ q p : ℕ, 0 < q ∧
        ChartPowerNearTranslation f q U P (oppositeRectangle A r)
          0 (oppositeReturnGamma * A.a / 2) ∧
        (∀ l ≤ q, PlaneSphereUnivalentOn (oppositeRectangle A (2 * r)) (ratIterate f l ∘ P)) ∧
        (∀ l < q, Disjoint ((ratIterate f l ∘ P) '' oppositeRectangle A (2 * r))
          (criticalSet Set.univ f.val)) ∧
        IsEarliestSmallReturn f U P A.a q p

end YeChenII.RtEarliestSpec
