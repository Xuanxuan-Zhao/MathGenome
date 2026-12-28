import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_05

noncomputable section
open MeasureTheory Set ExpandedFA.Models.CoordinateMultiplicationModel
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
namespace FourVolumeAnalysis.AN09.IntervalSpec

abbrev μ : Measure ℝ := volume.restrict (Icc 0 1)
abbrev H := Lp ℂ 2 μ
abbrev E := coordinatePVM (M := ℂ) μ
abbrev A := PVMSpec.pvmIntegralValue E Complex.ofReal

def coordinate : Prop :=
  SymmetricSpec.selfAdjoint A ∧
  (∃ T : H →L[ℂ] H, T.toPMap ⊤ = A ∧
    ∀ f : H, ⇑(T f) =ᵐ[μ] fun t => (t : ℂ) * f t) ∧
  ∀ f : H, E.diagonalMeasure f = μ.withDensity (fun t => ENNReal.ofReal (‖f t‖ ^ 2)) ∧
    NullSingletonClass (E.diagonalMeasure f)

def intervals : Prop := ∀ a b : ℝ, 0 < μ (Ioo a b) →
  ¬ FiniteDimensional ℂ (E (Ioo a b)).range

def spectra : Prop :=
  operatorSpectrum A = Complex.ofReal '' Icc 0 1 ∧
  GraphFredholm.Spec.essentialSpectrumValue A = Complex.ofReal '' Icc 0 1

end FourVolumeAnalysis.AN09.IntervalSpec
