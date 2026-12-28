import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEquation

open MeasureTheory Filter VariationalNotes.Sobolev
open scoped Topology
namespace FourVolumeAnalysis.AN17.D03_05.Spec
open MassEnergy.Spec

def Compactness : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (m : ℝ), 0 < m → ∀ a : ℕ → Space d, (∀ j, MassValue (a j) = m) →
    Tendsto (fun j => (EnergyValue p hp (a j) : EReal)) atTop (𝓝 (InfimumValue p hp m)) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (y : ℕ → Domain d) (v : ℕ → Space d) (u : Space d),
      (∀ j, ∀ᵐ x ∂volume, value ⊤ 1 Exponent.two (v j) x =
        value ⊤ 1 Exponent.two (a (k j)) (x + y j)) ∧
      Tendsto v atTop (𝓝 u) ∧ MassValue u = m ∧
      (EnergyValue p hp u : EReal) = InfimumValue p hp m

def Attainment : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (m : ℝ), 0 < m → ∃ u : Space d, MassValue u = m ∧
      (EnergyValue p hp u : EReal) = InfimumValue p hp m

def Equation : Prop := MassEquation.Spec.WeakEquation

end FourVolumeAnalysis.AN17.D03_05.Spec
