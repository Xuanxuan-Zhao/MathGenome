import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CubePoincare
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak

open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17
open CubePoincare

/-- Strong local convergence on coordinate cubes. Containment of the open
cube alone suffices, also for the finite endpoint p = 1. -/
def Specs.cubeCompact : Prop :=
  ∀ {n m : ℕ} {Ω : Opens (Domain n)} (p : Exponent)
    (u : ℕ → W1p Ω m p) (v : W1p Ω m p),
    Tendsto (fun j => toWeakSpace ℝ _ (u j)) atTop (𝓝 (toWeakSpace ℝ _ v)) →
    ∀ (a : Domain n) (r : ℝ), 0 < r → cube a r ≤ Ω →
      Tendsto (fun j => eLpNorm (fun x => value Ω m p (u j) x - value Ω m p v x)
        p.ennreal (domainMeasure (cube a r))) atTop (𝓝 0)

end FourVolumeAnalysis.AN17
