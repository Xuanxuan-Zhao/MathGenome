import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Specs.JointExpansions.AN13

universe u v

def exists_isBest_of_finiteDimensional : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) [FiniteDimensional 𝕜 V] (f : X), ∃ v, IsBest f (V : Set X) v

def IsBest.unique : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {f : X} {S : Set X} {v w : X}, Convex ℝ S → IsBest f S v → IsBest f S w → v = w

end Specs.JointExpansions.AN13
