import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.WithTop

open Filter Topology

namespace FourVolumes.AN05.Specs

/-- The fallback in unbotD is the truncation floor, including for bottom data. -/
def continuousMajorants : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    (b : X → WithBot ℝ), UpperSemicontinuous b →
    ∃ g : ℕ → X → ℝ,
      (∀ j x, g j x = ⨆ y, max ((b y).unbotD (-(j : ℝ))) (-(j : ℝ)) -
        (j : ℝ) * dist x y) ∧
      (∀ j : ℕ, LipschitzWith (j : NNReal) (g j)) ∧
      (∀ j, Continuous (g j)) ∧
      (∀ j x, b x ≤ (g j x : WithBot ℝ)) ∧
      Antitone g ∧
      ∀ x, Tendsto (fun j => (g j x : WithBot ℝ)) atTop (𝓝 (b x))

end FourVolumes.AN05.Specs
