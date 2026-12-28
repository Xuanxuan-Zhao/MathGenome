import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Shift
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_02

namespace FourVolumeAnalysis.AN09.ShiftSpec
open scoped ComplexConjugate
open Specs.FourVolumeAnalysis.AN09

def shiftInterior : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 →
    (∀ x : ShiftSpace, (1 - ‖z‖) * ‖x‖ ≤ ‖forwardShift x - z • x‖) ∧
    (∃ v : ShiftSpace, (∀ n : ℕ, v n = conj z ^ n) ∧
      (∀ x : ShiftSpace, inner ℂ v (forwardShift x - z • x) = 0) ∧
      (backwardShift - conj z • ContinuousLinearMap.id ℂ ShiftSpace).ker =
        Submodule.span ℂ {v}) ∧
    z ∈ residualSpectrum forwardShift

def shiftCircle : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 →
    (backwardShift - conj z • ContinuousLinearMap.id ℂ ShiftSpace).ker = ⊥ ∧
    z ∈ continuousSpectrum forwardShift

def shiftExterior : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → z ∈ resolventSet ℂ forwardShift

end FourVolumeAnalysis.AN09.ShiftSpec
