import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SobolevNorm

noncomputable section
open MeasureTheory Complex
open scoped ContDiff
namespace FourVolumeAnalysis.AN04

def planePartial (v : ℂ) (f : ℂ → ℂ) (z : ℂ) := fderiv ℝ f z v

/-- Common upper bound on the six ordinary partials through order two.
For smooth compactly supported fields the least such bound is the maximum
of their supremum norms. -/
def PlaneC2Bound (f : ℂ → ℂ) (M : ℝ) : Prop :=
  (∀ z, ‖f z‖ ≤ M) ∧
  (∀ z, ‖planePartial 1 f z‖ ≤ M) ∧
  (∀ z, ‖planePartial I f z‖ ≤ M) ∧
  (∀ z, ‖planePartial 1 (planePartial 1 f) z‖ ≤ M) ∧
  (∀ z, ‖planePartial I (planePartial 1 f) z‖ ≤ M) ∧
  (∀ z, ‖planePartial I (planePartial I f) z‖ ≤ M)

namespace Expected

def h2Multiply : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (μ : ℂ → ℂ) (M : ℝ),
    ContDiff ℝ ∞ μ → HasCompactSupport μ → PlaneC2Bound μ M →
    ∀ u : PlaneL2, MemPlaneH2 u →
    ∃ w : PlaneL2, (⇑w =ᵐ[volume] fun z => μ z * u z) ∧ MemPlaneH2 w ∧
      planeH2Norm w ≤ C * M * planeH2Norm u

def h2Support : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (μ : ℂ → ℂ) (M : ℝ),
    ContDiff ℝ ∞ μ → tsupport μ ⊆ Metric.closedBall 0 R → PlaneC2Bound μ M →
    ∃ w : PlaneL2, ⇑w =ᵐ[volume] μ ∧ MemPlaneH2 w ∧ planeH2Norm w ≤ C * M

end Expected
end FourVolumeAnalysis.AN04
