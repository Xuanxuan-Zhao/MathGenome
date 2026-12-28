import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.CyclicPvm
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open ExpandedFA.SpectralMeasure MeasureTheory
open scoped ENNReal InnerProductSpace
namespace FourVolumeAnalysis.AN09.PVMSpec
universe u v

def pvmSum : Prop := ∀ {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : ProjectionValuedMeasure Ω H),
    ∃ S : Set H, (∀ x ∈ S, x ≠ 0) ∧
    let μ := fun i : S => E.diagonalMeasure i.val
    let G : S → Type u := fun i : S => Lp ℂ 2 (μ i)
    ∃ V : ∀ i, G i →ₗᵢ[ℂ] H,
      (∀ i : S, LinearMap.range (V i).toLinearMap =
        (Submodule.span ℂ {y : H | ∃ B, MeasurableSet B ∧ E B i.val = y}).topologicalClosure) ∧
      IsHilbertSum ℂ G V ∧
      (∀ i B (hB : MeasurableSet B) (g : G i),
        V i ((ContinuousLinearMap.mul ℂ ℂ).holderL (μ i) ∞ 2 2
          (indicatorConstLp ∞ hB (measure_ne_top (μ i) B) (1 : ℂ)) g) = E B (V i g)) ∧
      ∃ U : lp G 2 ≃ₗᵢ[ℂ] H, ∀ h : lp G 2,
        HasSum (fun i => V i (h i)) (U h) ∧
        {i : S | h i ≠ (0 : G i)}.Countable ∧
        ∀ B, MeasurableSet B → E.diagonalMeasure (U h) B =
          ∑' i : S, ∫⁻ s in B, ‖(h i : Lp ℂ 2 (μ i)) s‖ₑ ^ 2 ∂μ i

end FourVolumeAnalysis.AN09.PVMSpec
