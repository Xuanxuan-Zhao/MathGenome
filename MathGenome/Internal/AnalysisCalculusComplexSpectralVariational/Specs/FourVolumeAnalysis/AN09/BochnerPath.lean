import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.InnerProductSpace.Basic

open MeasureTheory Set

namespace Specs.FourVolumeAnalysis.AN09

def bochnerPath : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} {v : ℝ → H}, MemLp v 2 (volume.restrict (uIcc a b)) →
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ t in a..x, v t) a b ∧
    ∀ᵐ x ∂volume.restrict (uIcc a b), HasDerivAt (fun y ↦ ∫ t in a..y, v t) (v x) x

end Specs.FourVolumeAnalysis.AN09
