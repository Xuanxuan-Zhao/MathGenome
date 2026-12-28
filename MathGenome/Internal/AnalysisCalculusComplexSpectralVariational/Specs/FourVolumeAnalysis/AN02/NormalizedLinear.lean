import Mathlib.Analysis.Normed.Operator.Basic

namespace Specs.FourVolumeAnalysis.AN02

def normalizedLinear : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X ≃L[ℝ] Y) (T : X →L[ℝ] Y) {q : ℝ},
    ‖ContinuousLinearMap.id ℝ X - A.symm.toContinuousLinearMap.comp T‖ ≤ q →
    q < 1 →
    ∃ e : X ≃L[ℝ] Y, e.toContinuousLinearMap = T ∧
      ∀ v : Y, ‖e.symm v‖ ≤ ‖A.symm v‖ / (1 - q)

end Specs.FourVolumeAnalysis.AN02
