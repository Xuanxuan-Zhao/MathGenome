import Mathlib.Analysis.ODE.ExistUnique

open Set

namespace Specs.FourVolumeAnalysis.AN17

/-- Forward trajectories, represented by functions on ℝ. At zero the
trajectory admits a differentiable extension to negative times. -/
def boundedFlow : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (W : X → X), LocallyLipschitz W → (∀ x, ‖W x‖ ≤ 1) →
    ∃ F : X → ℝ → X,
      ContinuousOn (Function.uncurry F) (univ ×ˢ Ici 0) ∧
      ∀ x, F x 0 = x ∧ ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (F x) (-W (F x t)) t ∧
        ‖F x t - x‖ ≤ t ∧ (W x = 0 → F x t = x)

end Specs.FourVolumeAnalysis.AN17
