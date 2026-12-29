import Mathlib.Topology.ContinuousMap.Weierstrass

namespace Specs.FourVolumes.AN01

def polynomialApproximationUnitInterval : Prop :=
  ∀ (g : C(Set.Icc (0 : ℝ) 1, ℝ)) (η : ℝ), 0 < η →
    ∃ q : Polynomial ℝ, (⨆ t : Set.Icc (0 : ℝ) 1, |q.eval t.val - g t|) < η

end Specs.FourVolumes.AN01
