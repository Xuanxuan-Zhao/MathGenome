import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DefectMeasures

noncomputable section
open MeasureTheory TopologicalSpace Filter VariationalNotes.Sobolev
open scoped Topology ContDiff
namespace FourVolumeAnalysis.AN17.DefectBound.Spec
open FourVolumeAnalysis.AN17.DefectMeasures.Spec

/-- The two local density limits suffice, even without common compact
support or a separate global bound on the H¹ norms. -/
def LocalEstimate : Prop :=
  ∀ {d : ℕ} {S : ℝ}, Admissible d S →
    ∀ (v : ℕ → H1 (⊤ : Opens (Domain d)) 1) (μ ν : Measure (Domain d)),
    Tendsto (fun j => ‖value ⊤ 1 Exponent.two (v j)‖) atTop (𝓝 0) →
    WeakStar (fun j => gradientDensity ⊤ (v j)) μ →
    WeakStar (fun j => criticalDensity ⊤ (v j)) ν →
    ∀ φ : Domain d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    S * (∫ x, |φ x| ^ criticalExponent d ∂ν) ^ (2 / criticalExponent d) ≤
      ∫ x, |φ x| ^ 2 ∂μ

end FourVolumeAnalysis.AN17.DefectBound.Spec
