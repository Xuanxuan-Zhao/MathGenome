import MathGenome.Internal.LinearPDE.P201Specs.Heat.WeakComparison
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SpatialTrace

open Set MeasureTheory P201Specs P201Specs.Heat.WeakComparison
namespace FourVolumes.EQ01.ParabolicOrder.Spec

/-- EQ01-C05-13, heat equation. EnergyPath uses the distributional derivative
paired against each spatial test through the real L² pivot. Both equations
and the order of the sources allow test-dependent exceptional times. -/
def comparison : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m + 1)) (hΩ : IsBoundedLipschitzOpen Ω)
    (tr : H ℝ Ω 1 →L[ℝ] Hhalf Ω hΩ), P201Specs.Trace.AgreesWithSmooth tr →
    ∀ (T : {t : ℝ // 0 < t}) (A : Coefficient (m + 1)) (ν : ℝ),
    BoundedElliptic Ω T.val A ν →
    ∀ (u v : ℝ → H ℝ Ω 1) (du dv f g : ℝ → Hminus1 ℝ Ω)
      (U V : ℝ → P201Specs.Lp ℝ Ω 2),
    EnergyPath Ω T.val u du U → EnergyPath Ω T.val v dv V →
    BulkOrder Ω (U 0) (V 0) → LateralOrder Ω hΩ tr T.val u v →
    (∀ η : H10 ℝ Ω, ∀ᵐ t ∂Time.timeMeasure T,
      du t η + form Ω (A t) (u t) η.val = f t η) →
    (∀ η : H10 ℝ Ω, ∀ᵐ t ∂Time.timeMeasure T,
      dv t η + form Ω (A t) (v t) η.val = g t η) →
    (∀ η : H10 ℝ Ω, Nonnegative Ω η → ∀ᵐ t ∂Time.timeMeasure T, f t η ≤ g t η) →
    ∀ t ∈ Icc 0 T.val, BulkOrder Ω (U t) (V t)

end FourVolumes.EQ01.ParabolicOrder.Spec
