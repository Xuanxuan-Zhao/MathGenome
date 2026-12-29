import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Topology.ContinuousMap.Basic

namespace Specs.FourVolumes.AN05

def circleMinorant : Prop :=
  ∀ (h : C(Circle, ℝ)) (ε : ℝ), 0 < ε →
    ∃ g : Polynomial ℂ, ∀ z : Circle,
      h z - ε < (g.eval (z : ℂ)).re ∧ (g.eval (z : ℂ)).re < h z

end Specs.FourVolumes.AN05
