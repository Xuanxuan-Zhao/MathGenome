import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact

namespace PC2D1.TOP01

universe u

/-- Continuous maps separating every pair at distance at least the positive scale
`e`. The ambient continuous map space carries its usual supremum metric. -/
def Sep (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) (e : ℝ) (_he : 0 < e) :
    Set C(X, EuclideanSpace ℝ (Fin (2 * n + 1))) :=
  {g | ∀ x y : X, e ≤ dist x y → g x ≠ g y}

def SepType : Type (u + 1) :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (n : ℕ) (e : ℝ), 0 < e → Set C(X, EuclideanSpace ℝ (Fin (2 * n + 1)))

end PC2D1.TOP01
