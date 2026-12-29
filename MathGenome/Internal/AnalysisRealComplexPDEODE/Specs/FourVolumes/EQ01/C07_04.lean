import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import Mathlib.Analysis.Normed.Module.DoubleDual

namespace FourVolumes.EQ01.C07_04.Spec
open Metric
universe u v

/-- The isomorphism bundles the real coupling, with a(x,y) = A x y.
Reflexivity is surjectivity of canonical evaluation. -/
def optimalBounds : Prop :=
  ∀ {V : Type u} {W : Type v} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W] [CompleteSpace V] [CompleteSpace W]
    [Nontrivial V] [Nontrivial W],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W) →
    ∀ A : V ≃L[ℝ] StrongDual ℝ W,
    let a : Forms.Spec.Coupling V W := A.toContinuousLinearMap
    let β := ‖A.symm.toContinuousLinearMap‖⁻¹
    (0 < β) ∧
    sInf ((fun x => sSup ((fun y => |a x y|) '' sphere 0 1)) '' sphere 0 1) = β ∧
    sInf ((fun y => sSup ((fun x => |a x y|) '' sphere 0 1)) '' sphere 0 1) = β ∧
    (∀ (u x : V) (f : StrongDual ℝ W), A u = f →
      β * ‖u - x‖ ≤ ‖f - A x‖ ∧ ‖f - A x‖ ≤ ‖a‖ * ‖u - x‖) ∧
    (∀ T : Submodule ℝ W, IsClosed (T : Set W) → T ≠ ⊤ →
      ∀ u : V, ∃ x : V, u - x ≠ 0 ∧ A u - A x ≠ 0 ∧ ∀ y ∈ T, (A u - A x) y = 0)

end FourVolumes.EQ01.C07_04.Spec
