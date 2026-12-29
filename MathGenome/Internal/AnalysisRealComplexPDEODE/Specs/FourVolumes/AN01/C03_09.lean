import Mathlib.Topology.MetricSpace.Basic

open scoped Topology

universe u

/-- AN01-C03-09. A single fixed point and both error bounds for every exact orbit. -/
def Specs.FourVolumes.AN01.contractionPrinciple : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → X) (q : ℝ), 0 ≤ q → q < 1 →
    (∀ a b, dist (T a) (T b) ≤ q * dist a b) →
    ∃ p : X, T p = p ∧ (∀ r : X, T r = r → r = p) ∧
      ∀ x : ℕ → X, (∀ n, x (n + 1) = T (x n)) →
        Filter.Tendsto x Filter.atTop (𝓝 p) ∧
        ∀ n : ℕ,
          dist (x n) p ≤ q ^ n * dist (x 1) (x 0) / (1 - q) ∧
          dist (x n) p ≤ dist (x (n + 1)) (x n) / (1 - q)
