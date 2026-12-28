import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.WholeSobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Weak

open MeasureTheory Filter TopologicalSpace VariationalNotes.Sobolev
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN17
open WholeSobolev

/-- Tightness at the origin is expressed by arbitrarily small eventual L² tails. -/
def Specs.tightCompact : Prop :=
  ∀ {d : ℕ} [NeZero d] {m p : ℝ}, 0 < m → p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)) →
    ∀ a : ℕ → Space d, Bornology.IsBounded (Set.range a) →
    (∀ j, MassEnergy.Spec.MassValue (a j) = m) →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop,
      eLpNorm (value ⊤ 1 Exponent.two (a j)) 2
        (volume.restrict (Metric.ball 0 R)ᶜ) < ε) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ u : Space d,
      Tendsto (fun j => toWeakSpace ℝ _ (a (k j))) atTop (𝓝 (toWeakSpace ℝ _ u)) ∧
      Tendsto (fun j => value ⊤ 1 Exponent.two (a (k j))) atTop
        (𝓝 (value ⊤ 1 Exponent.two u)) ∧
      MassEnergy.Spec.MassValue u = m ∧
      Tendsto (fun j => eLpNorm (scalar d (a (k j) - u)) (ENNReal.ofReal p) volume)
        atTop (𝓝 0)

end FourVolumeAnalysis.AN17
