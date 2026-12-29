import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
open scoped ENNReal
universe u v
namespace Specs.JointExpansions.AN13

def integralTriangle : Prop :=
  ∀ {X : Type u} {Y : Type v} {𝕜 : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p : ℝ), 1 ≤ p → ∀ (A : X × Y → 𝕜), Measurable A →
    (∫⁻ t, eLpNorm (fun x => A (x,t)) (ENNReal.ofReal p) μ ∂ν) < ∞ →
    (∀ᵐ x ∂μ, Integrable (fun t => A (x,t)) ν) ∧
    MemLp (fun x => ∫ t, A (x,t) ∂ν) (ENNReal.ofReal p) μ ∧
    eLpNorm (fun x => ∫ t, A (x,t) ∂ν) (ENNReal.ofReal p) μ ≤
      ∫⁻ t, eLpNorm (fun x => A (x,t)) (ENNReal.ofReal p) μ ∂ν

def integralTriangleSup : Prop :=
  ∀ {X : Type u} {Y : Type v} {𝕜 : Type}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [RCLike 𝕜]
    (ν : Measure Y) [IsFiniteMeasure ν] (A : C(Y × X, 𝕜)),
    Integrable (fun t => A.curry t) ν ∧
    (∀ x, (∫ t, A.curry t ∂ν) x = ∫ t, A (t,x) ∂ν) ∧
    ‖∫ t, A.curry t ∂ν‖ ≤ ∫ t, ‖A.curry t‖ ∂ν

end Specs.JointExpansions.AN13
