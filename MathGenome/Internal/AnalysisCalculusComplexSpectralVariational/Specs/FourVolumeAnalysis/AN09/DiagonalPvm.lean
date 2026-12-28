import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.PvmLocal
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open ExpandedFA.SpectralMeasure
namespace FourVolumeAnalysis.AN09.PVMSpec

instance : MeasurableSpace ℕ+ := ⊤
instance : MeasurableSingletonClass ℕ+ := ⟨fun _ => trivial⟩

abbrev SeqHilbert := lp (fun _ : ℕ+ => ℂ) 2

def diagonalPvm : Prop :=
  ∃ E : ProjectionValuedMeasure ℕ+ SeqHilbert,
    (∀ (B : Set ℕ+) (x : SeqHilbert) (n : ℕ+), E B x n = B.indicator (⇑x) n) ∧
    (∀ (x : SeqHilbert) (n : ℕ+),
      E.diagonalMeasure x {n} = ENNReal.ofReal (‖x n‖ ^ 2)) ∧
    ∀ f : ℕ+ → ℂ,
      (∀ x : SeqHilbert, x ∈ (pvmIntegralValue E f).domain ↔
        Summable (fun n => ‖f n‖ ^ 2 * ‖x n‖ ^ 2)) ∧
      ∀ (x : (pvmIntegralValue E f).domain) (n : ℕ+),
        pvmIntegralValue E f x n = f n * (x.val n)

end FourVolumeAnalysis.AN09.PVMSpec
