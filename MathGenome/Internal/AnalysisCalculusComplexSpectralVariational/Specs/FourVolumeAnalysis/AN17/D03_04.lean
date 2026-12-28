import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.BindingBounds

noncomputable section
open FourVolumeAnalysis.AN17.MassEnergy.Spec
namespace FourVolumeAnalysis.AN17.D03_04.Spec

def beta (d : ℕ) (p : ℝ) : ℝ := 1 + (p - 2) / (2 - (d : ℝ) * (p - 2) / 2)

def NegativityAndBinding : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))),
    (⊥ < InfimumValue p hp 1 ∧ InfimumValue p hp 1 < 0) ∧
    1 < beta d p ∧
    (∀ m : ℝ, 0 < m →
      (⊥ < InfimumValue p hp m ∧ InfimumValue p hp m < ⊤) ∧
      InfimumValue p hp m = (↑(m ^ beta d p) : EReal) * InfimumValue p hp 1 ∧
      ∀ l : ℝ, 0 < l → l < m →
        InfimumValue p hp m < InfimumValue p hp l + InfimumValue p hp (m - l)) ∧
    ContinuousOn (InfimumValue p hp) (Set.Ioi 0)

def BoundedMinimizers : Prop := BindingBounds.Spec.Bounded

end FourVolumeAnalysis.AN17.D03_04.Spec
