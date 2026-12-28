import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_11
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Multiplication

noncomputable section
open MeasureTheory
namespace FourVolumeAnalysis.AN09.BoundStateSpec
open WaveSpec SymmetricSpec

def μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
abbrev H := Lp ℂ 2 μ
def α : ℝ := Real.exp 1 / (Real.exp 1 - 1)

/-- Mathlib places the linear argument second. -/
def perturbation (u : H) : H →L[ℂ] H := (innerSL ℂ u).smulRight u

def statement : Prop :=
  1 < α ∧ ∃ (T : H →L[ℂ] H) (u g : H),
    (∀ f : H, ⇑(T f) =ᵐ[μ] fun x => (x : ℂ) * f x) ∧
    (⇑u =ᵐ[μ] fun _ => (1 : ℂ)) ∧
    (⇑g =ᵐ[μ] fun x => ((α : ℂ) - x)⁻¹) ∧
    g ≠ 0 ∧ inner ℂ u g = (Real.log (α / (α - 1)) : ℂ) ∧
    Real.log (α / (α - 1)) = 1 ∧
    IsSelfAdjoint (perturbation u) ∧ Specs.MemSchattenValue 1 (perturbation u) ∧
    (T + perturbation u) g = (α : ℂ) • g ∧
    ∃ (h₀ : selfAdjoint (T.toPMap ⊤)) (h : selfAdjoint ((T + perturbation u).toPMap ⊤)),
      acSpaceValue _ h₀ = ⊤ ∧
      ∀ plus : Bool, ∃ W : H →L[ℂ] H,
        HasOrdinaryWaveOperatorValue plus _ h _ h₀ W ∧ WaveCompleteValue _ h W ∧
        (∀ x, ‖W x‖ = ‖x‖) ∧ ∀ x, inner ℂ g (W x) = 0

end FourVolumeAnalysis.AN09.BoundStateSpec
