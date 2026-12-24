import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Resolvent
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Mollify

open Filter MeasureTheory Set
open scoped ContDiff

namespace YeChenII.SmoothResolventSpec

open DiskSpec MultiplierL2Spec ResolventSpec MollifySpec

/-- A compactly supported function with square-integrable weak derivatives of all
orders has a smooth representative with the same support constraint. Every
iterated real partial derivative of its mollifications converges uniformly. -/
def smooth_representative_type : Prop :=
  ∀ (u : PlaneL2) (K : Set ℂ), IsCompact K →
    (∀ᵐ z ∂planeArea, z ∉ K → u z = 0) →
    (∀ n, HasSobolevOrder n u) →
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ f =ᵐ[planeArea] u ∧ tsupport f ⊆ K ∧
      ∀ es : List ℂ,
        TendstoUniformly (fun r : radius => iterPartial es (smooth r u))
          (iterPartial es f) SmallRadii

/-- The unique square-integrable solution has a smooth representative supported
in the union of the supports of the two data functions. -/
def smooth_solution_type : Prop :=
  ∀ (S : PlaneL2 →ₗᵢ[ℂ] PlaneL2), HasBeurlingSymbol S →
    ∀ (b β : ℂ → ℂ) (k : ℝ),
      ContDiff ℝ ∞ b → HasCompactSupport b →
      ContDiff ℝ ∞ β → HasCompactSupport β →
      (∀ z, ‖β z‖ ≤ k) → k < 1 →
      ∃ (u : PlaneL2) (f : ℂ → ℂ),
        Solves S b β u ∧ (∀ v : PlaneL2, Solves S b β v → v = u) ∧
        ContDiff ℝ ∞ f ∧ f =ᵐ[planeArea] u ∧ tsupport f ⊆ tsupport b ∪ tsupport β

end YeChenII.SmoothResolventSpec
