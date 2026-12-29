import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory
open scoped ComplexConjugate

namespace JointExpansions.AN13.Specs

def lpVariation : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}, 1 < p →
    ∀ {r w : X → 𝕜}, MemLp r (.ofReal p) μ → MemLp w (.ofReal p) μ →
    Integrable (fun x => ‖r x‖ ^ (p - 2) • (conj (r x) * w x)) μ ∧
    ConvexOn ℝ Set.univ (fun t : ℝ => ∫ x, ‖r x - t • w x‖ ^ p ∂μ) ∧
    HasDerivAt (fun t : ℝ => ∫ x, ‖r x - t • w x‖ ^ p ∂μ)
      (-p * RCLike.re (∫ x, ‖r x‖ ^ (p - 2) • (conj (r x) * w x) ∂μ)) 0

end JointExpansions.AN13.Specs
