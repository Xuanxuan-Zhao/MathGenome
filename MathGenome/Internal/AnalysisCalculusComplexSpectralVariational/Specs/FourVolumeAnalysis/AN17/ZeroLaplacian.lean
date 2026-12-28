import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PDECoordinates
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.InteriorH2

open MeasureTheory P201Specs P201Specs.InteriorH2
namespace FourVolumeAnalysis.AN17.ZeroLaplacian.Spec

/-- Scalar H¹ in the coordinates of PDECoordinates.identification.
The weak identity is tested only against compactly supported smooth functions. -/
def Vanishing : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (Ω : Domain d) (w : H ℝ Ω 1) (h : Space d → ℝ),
    MemLp h 2 (domainMeasure Ω) →
    WeakEquation Ω (fun _ => ContinuousLinearMap.id ℝ (Space d)) w h →
    ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 w x = 0 → h x = 0

end FourVolumeAnalysis.AN17.ZeroLaplacian.Spec
