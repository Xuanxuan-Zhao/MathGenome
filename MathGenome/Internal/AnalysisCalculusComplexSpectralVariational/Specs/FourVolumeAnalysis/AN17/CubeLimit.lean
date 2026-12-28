import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev
import Mathlib.MeasureTheory.Integral.Average

open VariationalNotes.Sobolev MeasureTheory TopologicalSpace Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.CubeLimit.Spec

/-- The sup metric in coordinates gives the open cube of side r. -/
def AverageLimit : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent)
    (Z : Domain d → Gradient m d), MemLp Z p.ennreal (domainMeasure Ω) →
    ∀ᵐ x ∂domainMeasure Ω, Tendsto (fun r : ℝ =>
      ⨍ y in (WithLp.ofLp ⁻¹' Metric.ball x.ofLp (r / 2) : Set (Domain d)),
        ‖Z y - Z x‖ ^ p.real) (𝓝[>] 0) (𝓝 0)

end FourVolumeAnalysis.AN17.CubeLimit.Spec
