import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

namespace JointTopology.DRound
open scoped ContDiff

noncomputable def smoothMax (φ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (u + v + φ (u - v)) / 2

def Rounding : Prop :=
  ∀ e : ℝ, 0 < e → ∃ φ : ℝ → ℝ,
    ContDiff ℝ ∞ φ ∧ LipschitzWith 1 φ ∧
    (∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
      (e ≤ |w| → φ w = |w|)) ∧
    ContDiff ℝ ∞ (Function.uncurry (smoothMax φ)) ∧
    ∀ u v : ℝ,
      max u v ≤ smoothMax φ u v ∧ smoothMax φ u v ≤ max u v + e / 2 ∧
      (e ≤ |u - v| → smoothMax φ u v = max u v) ∧
      0 ≤ deriv (fun x => smoothMax φ x v) u ∧
      0 ≤ deriv (smoothMax φ u) v ∧
      deriv (fun x => smoothMax φ x v) u + deriv (smoothMax φ u) v = 1

end JointTopology.DRound
