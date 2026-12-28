import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LayerEstimate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubeDensity
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubeCompact
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_AFFINE_COMPARISON

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Set
open scoped Topology
namespace FourVolumeAnalysis.AN17
open CubeDensity

/-- Only the continuity-cube part of convergence is needed. On cubes contained
in Ω the two masses of the zero extensions are precisely these integrals. -/
def Specs.pointDensity : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] (Ω : Opens (Domain n))
    (p : Exponent), 1 < p.real →
    ∀ (f : Gradient m n → ℝ), Continuous f → QCSpecs.quasiconvexValue f →
    ∀ C : ℝ, (∀ Z, 0 ≤ f Z ∧ f Z ≤ C * (1 + ‖Z‖ ^ p.real)) →
    ∀ (u : ℕ → W1p Ω m p) (v : W1p Ω m p),
    Tendsto (fun j => toWeakSpace ℝ _ (u j)) atTop (𝓝 (toWeakSpace ℝ _ v)) →
    ∀ (μ ν : Measure (Domain n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ (x : Domain n) (r : ℝ), 0 < r → cube x r ⊆ Ω →
      μ (frontier (cube x r)) = 0 → ν (frontier (cube x r)) = 0 →
      Tendsto (fun j => ∫ y in cube x r, f (gradient Ω m p (u j) y)) atTop
        (𝓝 (μ.real (cube x r))) ∧
      Tendsto (fun j => ∫ y in cube x r, (1 + ‖gradient Ω m p (u j) y‖ ^ p.real)) atTop
        (𝓝 (ν.real (cube x r)))) →
    ∀ᵐ x ∂domainMeasure Ω, f (gradient Ω m p v x) ≤ (μ.rnDeriv volume x).toReal

end FourVolumeAnalysis.AN17
