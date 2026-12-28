import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MassEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Sobolev

noncomputable section
open MeasureTheory TopologicalSpace
open VariationalNotes.Sobolev (Domain Exponent)

namespace FourVolumeAnalysis.AN17.MassEnergy


/-- Squared L² norm of the scalar field. -/
def mass {d : ℕ} [NeZero d] (u : Sobolev.H1 (⊤ : Opens (Domain d)) 1) : ℝ :=
  ‖Sobolev.value ⊤ 1 Exponent.two u‖ ^ 2

/-- Subcritical focusing energy on the whole space. -/
def energy {d : ℕ} [NeZero d] (p : ℝ) (_hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ)))
    (u : Sobolev.H1 (⊤ : Opens (Domain d)) 1) : ℝ :=
  ‖Sobolev.gradient ⊤ 1 Exponent.two u‖ ^ 2 / 2 -
    (∫ x : Domain d, ‖Sobolev.value ⊤ 1 Exponent.two u x‖ ^ p) / p

/-- The constrained infimum I(m), with no prior boundedness assumption. -/
def infimum {d : ℕ} [NeZero d] (p : ℝ) (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) (m : ℝ) : EReal :=
  sInf {e : EReal | ∃ u : Sobolev.H1 (⊤ : Opens (Domain d)) 1,
    mass u = m ∧ e = (energy p hp u : EReal)}

end FourVolumeAnalysis.AN17.MassEnergy
