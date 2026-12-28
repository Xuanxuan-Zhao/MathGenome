import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CompactMap
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.Bounded

namespace Specs.FourVolumeAnalysis.AN17

universe u

def schauder : Prop :=
  ∀ (𝕜 : Type) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∀ C : Set X, C.Nonempty → IsClosed C → Convex ℝ C →
      ∀ T : C → C, CompactMap T → ∃ x : C, T x = x

def schaefer : Prop :=
  ∀ (𝕜 : Type) (X : Type u) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X],
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    ∀ T : X → X, Continuous T →
      (∀ B : Set X, Bornology.IsBounded B → IsCompact (closure (T '' B))) →
      Bornology.IsBounded {x : X | ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ x = t • T x} →
      ∃ x : X, T x = x

end Specs.FourVolumeAnalysis.AN17
