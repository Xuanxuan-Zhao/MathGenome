import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FredholmShift
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum

namespace FourVolumeAnalysis.AN09.C02_05.Spec
open Filter

def indexZero.{u,v} : Prop := FredholmShift.Spec.indexZero.{u,v}
def invertibility.{u,v} : Prop := FredholmShift.Spec.invertibility.{u,v}

def compactSpectrum : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (K : X →L[ℂ] X), IsCompactOperator K →
    (∀ ε : ℝ, 0 < ε → {z : ℂ | z ∈ spectrum ℂ K ∧ ε ≤ ‖z‖}.Finite) ∧
    (∀ z : ℂ, AccPt z (𝓟 (spectrum ℂ K)) → z = 0) ∧
    ∀ z : ℂ, z ≠ 0 → z ∈ spectrum ℂ K →
      (∃ x : X, x ≠ 0 ∧ K x = z • x) ∧
      ¬ AccPt z (𝓟 (spectrum ℂ K)) ∧
      FiniteDimensional ℂ (Module.End.maxGenEigenspace K.toLinearMap z) ∧
      0 < Module.finrank ℂ (Module.End.maxGenEigenspace K.toLinearMap z) ∧
      ∃ p : ℕ, 1 ≤ p ∧ ∀ m : ℕ, p ≤ m →
        Module.End.genEigenspace K.toLinearMap z m = Module.End.maxGenEigenspace K.toLinearMap z

end FourVolumeAnalysis.AN09.C02_05.Spec
