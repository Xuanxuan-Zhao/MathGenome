import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmLocal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Models.CoordinateMultiplicationModel

noncomputable section
open MeasureTheory ExpandedFA.Models.CoordinateMultiplicationModel
namespace FourVolumeAnalysis.AN09.MultiplicationSpec

/-- Includes volume and volume restricted to either open or closed unit interval. -/
def indicatorAction : Prop := ∀ (μ : Measure ℝ) (B : Set ℝ), MeasurableSet B →
    ∀ f : Lp ℂ 2 μ, ⇑(coordinatePVM μ B f) =ᵐ[μ] B.indicator (⇑f)

def diagonalDensity : Prop := ∀ (μ : Measure ℝ) (f : Lp ℂ 2 μ),
    (coordinatePVM μ).diagonalMeasure f =
      μ.withDensity (fun r => ENNReal.ofReal (‖f r‖ ^ 2))

def integralAction : Prop := ∀ (μ : Measure ℝ) (h : ℝ → ℂ), Measurable h →
    (∀ f : Lp ℂ 2 μ,
      f ∈ (PVMSpec.pvmIntegralValue (coordinatePVM μ) h).domain ↔
        MemLp (fun r => h r * f r) 2 μ) ∧
    ∀ f : (PVMSpec.pvmIntegralValue (coordinatePVM (M := ℂ) μ) h).domain,
      ⇑(PVMSpec.pvmIntegralValue (coordinatePVM μ) h f) =ᵐ[μ]
        fun r => h r * (f.val r)

end FourVolumeAnalysis.AN09.MultiplicationSpec
