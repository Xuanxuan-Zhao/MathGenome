import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

open Filter Topology

universe u

/-- AN01-C03-10. Both asymptotic statements apply independently to each orbit. -/
def Specs.FourVolumes.AN01.inexactContractionOrbits : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (T : X → X) (q : ℝ), 0 ≤ q → q < 1 →
    (∀ a b, dist (T a) (T b) ≤ q * dist a b) →
    ∃ p : X, T p = p ∧ (∀ r : X, T r = r → r = p) ∧
      ∀ (x : ℕ → X) (err : ℕ → ℝ), (∀ n, 0 ≤ err n) →
        (∀ n, dist (x (n + 1)) (T (x n)) ≤ err n) →
        (∀ N n : ℕ, N ≤ n →
          dist (x n) p ≤ q ^ (n - N) * dist (x N) p +
            ∑ k ∈ Finset.Ico N n, q ^ (n - 1 - k) * err k) ∧
        (Tendsto err atTop (𝓝 0) → Tendsto x atTop (𝓝 p)) ∧
        (∀ e : ℝ, 0 ≤ e → (∀ᶠ n in atTop, err n ≤ e) →
          limsup (fun n => dist (x n) p) atTop ≤ e / (1 - q))
