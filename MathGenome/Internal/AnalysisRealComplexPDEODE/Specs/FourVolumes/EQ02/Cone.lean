import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory FourVolumes.EQ02
namespace Specs.FourVolumes.EQ02

def coneType : Prop :=
  ∀ {ι : Type*} [Fintype ι] {I : Set ℝ} {A : ℝ → Matrix ι ι ℝ}
    {x : ℝ → ι → ℝ} {s : ℝ}, OrdConnected I → s ∈ I →
    (∀ i j, LocallyIntegrableOn (fun r => A r i j) I) →
    (∀ᵐ r ∂volume.restrict I, ∀ i j, i ≠ j → 0 ≤ A r i j) →
    LocallyACOn I x → 0 ≤ x s →
    (∀ᵐ r ∂volume.restrict I, (A r).mulVec (x r) ≤ deriv x r) →
    ∀ t ∈ I, s ≤ t → 0 ≤ x t ∧ (∀ i, 0 < x s i → 0 < x t i)

end Specs.FourVolumes.EQ02
