import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.AnnularPartition
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEnergy

open MeasureTheory VariationalNotes.Sobolev Filter Metric
open scoped Topology
namespace FourVolumeAnalysis.AN17.D03_03
open AnnularPartition MassEnergy.Spec

/-- The three mass limits are written directly as integrals against |u_j|² dx
on the relabeled sequence. -/
def Cutting : Prop :=
  ∀ {d : ℕ} [NeZero d] (u : ℕ → Whole d) (m a : ℝ),
    (∃ M : ℝ, ∀ j, ‖u j‖ ≤ M) → 0 < a → a < m →
    ∀ (y : ℕ → Domain d) (r R : ℕ → ℝ),
    (∀ j, 0 < r j ∧ r j < R j) → Tendsto r atTop atTop →
    Tendsto (fun j => R j - r j) atTop atTop →
    Tendsto (fun j => ∫ x in ball (y j) (r j), density (u j) x) atTop (𝓝 a) →
    Tendsto (fun j => ∫ x in ball (y j) (R j) \ ball (y j) (r j), density (u j) x)
      atTop (𝓝 0) →
    Tendsto (fun j => ∫ x in (ball (y j) (R j))ᶜ, density (u j) x) atTop (𝓝 (m - a)) →
    ∀ (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))),
    ∃ v w : ℕ → Whole d,
      Tendsto (fun j => MassValue (v j)) atTop (𝓝 a) ∧
      Tendsto (fun j => MassValue (w j)) atTop (𝓝 (m - a)) ∧
      Tendsto (fun j => EnergyValue p hp (u j) -
        (EnergyValue p hp (v j) + EnergyValue p hp (w j))) atTop (𝓝 0)

end FourVolumeAnalysis.AN17.D03_03
