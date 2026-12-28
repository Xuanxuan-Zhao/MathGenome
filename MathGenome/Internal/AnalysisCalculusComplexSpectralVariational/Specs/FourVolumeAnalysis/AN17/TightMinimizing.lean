import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_03

open MeasureTheory VariationalNotes.Sobolev Filter Metric Topology
namespace FourVolumeAnalysis.AN17.TightMinimizing
open AnnularPartition MassEnergy.Spec

/-- Tightness of the squared densities on a subsequence, with one choice
of centers for all tolerances. -/
def Statement : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (m : ℝ), 0 < m → ∀ u : ℕ → Whole d, (∀ j, MassValue (u j) = m) →
    Tendsto (fun j => (EnergyValue p hp (u j) : EReal)) atTop (𝓝 (InfimumValue p hp m)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → Domain d,
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ᶠ j in atTop, m - ε < ∫ x in ball (y j) R, density (u (φ j)) x

end FourVolumeAnalysis.AN17.TightMinimizing
