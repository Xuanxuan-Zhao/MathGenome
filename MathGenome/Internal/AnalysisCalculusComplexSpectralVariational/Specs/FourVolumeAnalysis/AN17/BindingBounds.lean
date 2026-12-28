import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEnergy

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter
open scoped Topology
open FourVolumeAnalysis.AN17.MassEnergy.Spec

namespace FourVolumeAnalysis.AN17.BindingBounds.Spec

def Competitors : Prop :=
  ∀ {d : ℕ} [NeZero d] (m : ℝ), 0 < m → ∃ u : Space d, MassValue u = m

def Coercive : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (m : ℝ), 0 < m → ∃ B : ℝ, ∀ u : Space d, MassValue u = m →
      ‖gradient ⊤ 1 Exponent.two u‖ ^ 2 / 4 - B ≤ EnergyValue p hp u

def FiniteInfimum : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (m : ℝ), 0 < m → ⊥ < InfimumValue p hp m ∧ InfimumValue p hp m < ⊤

def Negative : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))),
    InfimumValue p hp 1 < 0

def Bounded : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (m : ℝ), 0 < m → ∀ u : ℕ → Space d, (∀ n, MassValue (u n) = m) →
    Tendsto (fun n => (EnergyValue p hp (u n) : EReal)) atTop (𝓝 (InfimumValue p hp m)) →
    ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C

end FourVolumeAnalysis.AN17.BindingBounds.Spec
