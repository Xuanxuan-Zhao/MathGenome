import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowLocal
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtShift

namespace YeChenII.TermReverseSpec

open CoefficientSpec (SphereCoefficient)
open RatdefsSpec (Rat)
open RtShiftSpec (SmallReturnHypotheses SmallReturnSeparation)
open RtTwoSpec (fixedReturnFilter)
open FlowLocalSpec (LocalTranslations)

/-- Proposition 8.2. With `none` the input sequences have ordinary limits,
and the conclusion is along a nontrivial refinement of the cofinite filter.
With `some U` all limits use the given free ultrafilter. The single family of
positive times works for all offsets in `(-2, 2)` on the same closed disk. -/
def termReverse_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (μ : SphereCoefficient Set.univ)
    (u : Option LimitSpec.FreeUltrafilter)
    (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ) (R₁ : ℝ),
    let l := fixedReturnFilter u
    SmallReturnHypotheses l f μ x ℓ h η v →
    SmallReturnSeparation l f x ℓ h →
    0 < R₁ → LocalTranslations l (fun _ => f.val) x ℓ v R₁

end YeChenII.TermReverseSpec
