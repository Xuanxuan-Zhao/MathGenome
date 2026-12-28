import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmBounded
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory
open scoped ENNReal InnerProductSpace
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

/-- The cyclic summand for any measurable base, including the real and complex
Borel spaces. Indicator multiplication uses the L∞ × L² Hölder product. -/
def cyclicPvm : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H) (x : H),
    let μ := E.diagonalMeasure x
    let K := (Submodule.span ℂ {y : H | ∃ B, MeasurableSet B ∧ E B x = y}).topologicalClosure
    ∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] K,
      (∀ f : SimpleFunc Ω ℂ,
        (U ((f.memLp_of_isFiniteMeasure 2 μ).toLp f) : H) = E.spectralIntegral f x) ∧
      ∀ B : Set Ω, ∀ hB : MeasurableSet B,
        (∀ y ∈ K, E B y ∈ K) ∧ (∀ y ∈ Kᗮ, E B y ∈ Kᗮ) ∧
        ∀ g : Lp ℂ 2 μ,
          (U ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2
            (indicatorConstLp ∞ hB (measure_ne_top μ B) (1 : ℂ)) g) : H) = E B (U g)

end FourVolumeAnalysis.AN09.PVMSpec
