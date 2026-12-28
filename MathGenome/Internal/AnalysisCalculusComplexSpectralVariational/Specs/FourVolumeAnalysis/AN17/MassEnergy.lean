import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev

/-! AN-17, Chapter 8, mass-constrained minimization (paper.tex 12661–12673). -/
noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev

namespace FourVolumeAnalysis.AN17.MassEnergy.Spec

/-- The single real component uses the Euclidean norm on the one-dimensional fiber. -/
abbrev Space (d : ℕ) := H1 (⊤ : Opens (Domain d)) 1

def MassType := {d : ℕ} → [NeZero d] → Space d → ℝ
def MassValue : MassType :=
  fun {_} [_] u => ‖value ⊤ 1 Exponent.two u‖ ^ 2

def EnergyType := {d : ℕ} → [NeZero d] → (p : ℝ) →
  p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)) → Space d → ℝ

/-- The attractive term uses the integral of the p-th power on all of ℝᵈ. -/
def EnergyValue : EnergyType :=
  fun {d} [_] p _ u =>
    ‖gradient ⊤ 1 Exponent.two u‖ ^ 2 / 2 -
      (∫ x : Domain d, ‖value ⊤ 1 Exponent.two u x‖ ^ p) / p

def InfimumType := {d : ℕ} → [NeZero d] → (p : ℝ) →
  p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)) → ℝ → EReal

def InfimumValue : InfimumType :=
  fun {d} [_] p hp m =>
    sInf {e : EReal | ∃ u : Space d, MassValue u = m ∧ e = (EnergyValue p hp u : EReal)}

end FourVolumeAnalysis.AN17.MassEnergy.Spec
