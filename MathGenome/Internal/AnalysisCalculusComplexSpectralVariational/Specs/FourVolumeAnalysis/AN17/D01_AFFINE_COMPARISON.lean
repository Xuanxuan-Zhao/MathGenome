import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubeLimit

noncomputable section
open VariationalNotes.Sobolev MeasureTheory TopologicalSpace Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17.AffineComparison

def linearPart {n m : ℕ} (A : Gradient m n) (z : Domain n) :
    VariationalNotes.Sobolev.Vector m :=
  WithLp.toLp 2 fun i => ∑ j, A (i,j) * z j

/-- The intercept b r specifies an affine map on the whole space for every side
length, hence in particular on every compactly contained centered cube.
The average includes the factor inverse cube volume. -/
def Spec : Prop :=
  ∀ {n m : ℕ} (Ω : Opens (Domain n)) (p : Exponent) (u : W1p Ω m p),
    ∀ᵐ x ∂domainMeasure Ω, ∃ b : ℝ → VariationalNotes.Sobolev.Vector m,
      Tendsto (fun r : ℝ =>
        (⨍ y in (WithLp.ofLp ⁻¹' Metric.ball x.ofLp (r / 2) : Set (Domain n)),
          ‖value Ω m p u y - (linearPart (gradient Ω m p u x) (y - x) + b r)‖ ^ p.real)
          / r ^ p.real) (𝓝[>] 0) (𝓝 0)

end FourVolumeAnalysis.AN17.AffineComparison
