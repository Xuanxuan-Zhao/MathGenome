import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveDefs
import Mathlib.Analysis.Fourier.LpSpace

noncomputable section
open MeasureTheory Filter ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Models.CoordinateMultiplicationModel
open scoped Topology Real
namespace FourVolumeAnalysis.AN09.FreeTransportSpec

abbrev Space := Lp ℂ 2 (volume : Measure ℝ)
abbrev FT := Lp.fourierTransformₗᵢ ℝ ℂ
def freq (r : ℝ) := 2 * π * r
theorem measurable_freq : Measurable freq := by unfold freq; fun_prop
def resolution : ProjectionValuedMeasure ℝ Space :=
  PVMSpec.pvmImageValue ((coordinatePVM volume).conjugate FT.symm) freq measurable_freq

abbrev operatorType := Operator ℂ Space Space
def operatorValue : operatorType := PVMSpec.pvmIntegralValue resolution Complex.ofReal

def multiplier : Prop :=
  (∀ f : Space, f ∈ operatorValue.domain ↔
    MemLp (fun r => (freq r : ℂ) * FT f r) 2 volume) ∧
  ∀ f : operatorValue.domain, ⇑(FT (operatorValue f)) =ᵐ[volume]
    fun r => (freq r : ℂ) * FT f.val r

def selfAdjoint : Prop := SymmetricSpec.selfAdjoint operatorValue

def density : Prop := ∀ (h : selfAdjoint) (f : Space),
  (WaveSpec.realResolutionValue operatorValue h).diagonalMeasure f =
    volume.withDensity (fun r => ENNReal.ofReal ((2 * π)⁻¹ * ‖FT f (r / (2 * π))‖ ^ 2))

def pureAC : Prop := ∀ h : selfAdjoint, WaveSpec.acSpaceValue operatorValue h = ⊤

def translation : Prop := ∀ (h : selfAdjoint) (t : ℝ) (f : Space),
  ⇑(WaveSpec.waveEvolutionValue operatorValue h (-t) f) =ᵐ[volume] fun x => f (x - t)

def generator : Prop := ∀ (h : selfAdjoint) (f g : Space),
  Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (WaveSpec.waveEvolutionValue operatorValue h (-t) f - f))
    (𝓝[>] 0) (𝓝 g) ↔ (f, g) ∈ ((-Complex.I) • operatorValue).graph

end FourVolumeAnalysis.AN09.FreeTransportSpec
