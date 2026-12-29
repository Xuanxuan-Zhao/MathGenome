import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_03
import Mathlib.Analysis.Normed.Module.DoubleDual

namespace Specs.FourVolumes.EQ01
open FourVolumes.EQ01.Forms.Spec
universe u v

def banachNecasBabuska : Prop :=
  ∀ {V : Type u} {W : Type v} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W] [CompleteSpace V] [CompleteSpace W],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W) →
    ∀ A : Coupling V W,
    (∃ e : V ≃L[ℝ] (W →L[ℝ] ℝ), ⇑e = ⇑A) ↔
      ∃ β : ℝ, 0 < β ∧ (∀ x, β * ‖x‖ ≤ ‖A x‖) ∧
        ∀ w : W, (∀ x, A x w = 0) → w = 0

def rightShiftObstruction : Prop :=
  let H := lp (fun _ : ℕ => ℝ) 2
  ∃ S : H →ₗᵢ[ℝ] H, (∀ x, S x 0 = 0) ∧ (∀ x n, S x (n+1) = x n) ∧
    (∀ y : H, y 0 ≠ 0 → y ∉ Set.range S) ∧ ¬ Function.Surjective S

end Specs.FourVolumes.EQ01
