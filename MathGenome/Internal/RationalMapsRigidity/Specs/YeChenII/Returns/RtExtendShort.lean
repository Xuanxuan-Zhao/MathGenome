import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEarliest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

namespace YeChenII.RtExtendShortSpec

open DiskSpec (UnitPhase S)
open RatdefsSpec (Rat)
open CoefficientSpec (SphereCoefficient)
open LimitSpec (chartInverse)
open RtOppDataSpec
open Set

/-- A uniform propagation estimate for the short displacement of an iterate.
The horizontal mean is taken over every period segment in the trim. -/
def PropagatedReturn {d : ℕ} (f : Rat d) (U : Set ℂ) (P : ℂ → S)
    (V : Set ℂ) (a C : ℝ) (l : ℕ) (m : ℂ) : Prop :=
  let D : ℂ → ℂ := fun z => chartInverse U P (RatdefsSpec.ratIterate f l (P z)) - z
  V ⊆ chartReturnDomain f l U P ∧
    (∀ z ∈ V, z + (a : ℂ) ∈ V → D (z + (a : ℂ)) = D z) ∧
    (∀ z ∈ V, ‖D z - m‖ ≤ C * a ^ 2 / Real.sqrt a) ∧
    (∀ z ∈ V, z + (a : ℂ) ∈ V →
      m = (a : ℂ)⁻¹ * ∫ t in (0 : ℝ)..a, D (z + (t : ℂ)))

/-- The short returns through the balanced time, including the bound for the
mean of the earliest small return and separation for every earlier time. -/
def extend_short_opposite_returns_type : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {d : ℕ} (_hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient Set.univ) (ν : UnitPhase)
      (I : OppositeInitialData) (A : OppositeChoice) (s : ℕ) (b₁ : ℝ),
      IsOppositeInitialData f μ ν I → IsOppositeChoice f I A →
      I.a₀ ≤ δ → 0 < s → A.a ≤ b₁ → b₁ ≤ 2 * A.a →
      let a := A.a
      let r := Real.sqrt a
      let U := oppositeChartDomain I A
      let P := oppositeChart I A
      let V := oppositeRectangle A (4 * r)
      let γ := oppositeReturnGamma
      ChartPowerNearTranslation f s U P (oppositeRectangle A (-(A.b + r)))
        (-(A.sign * b₁ : ℝ) : ℂ) (2 * a ^ 6) →
      ∃ q p : ℕ, 0 < q ∧
        ChartPowerNearTranslation f q U P (oppositeRectangle A r) 0 (γ * a / 2) ∧
        (∀ l ≤ q, DiskSpec.PlaneSphereUnivalentOn (oppositeRectangle A (2 * r))
          (RatdefsSpec.ratIterate f l ∘ P)) ∧
        (∀ l < q, Disjoint ((RatdefsSpec.ratIterate f l ∘ P) '' oppositeRectangle A (2 * r))
          (DegreeDefsSpec.criticalSet Set.univ f.val)) ∧
        IsEarliestSmallReturn f U P a q p ∧
        (∀ l, 0 < l → l ≤ q →
          (∃ z : chartReturnDomain f l U P, z.val ∈ V ∧
              ‖chartReturnDisplacement f l U P z‖ ≤ 2 * γ * a) →
          ∃ m, PropagatedReturn f U P V a C l m ∧ ‖m‖ ≤ 3 * γ * a) ∧
        (∃ m, PropagatedReturn f U P V a C p m ∧ ‖m‖ ≤ 2 * γ * a) ∧
        (∀ l, 0 < l → l < p → ∀ z : chartReturnDomain f l U P, z.val ∈ V →
          γ * a / 2 < ‖chartReturnDisplacement f l U P z‖)

end YeChenII.RtExtendShortSpec
