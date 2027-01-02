import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Bounded

namespace PC2D1.TOP01.PathMesh
universe u
noncomputable section

def error (r : ℝ) (n : ℕ) : ℝ := r / 2^(n+3)

/-- Uniform partition with vertices i / count for 0 ≤ i ≤ count.
Values past count are ignored. -/
structure Grid (X : Type u) where
  count : ℕ
  value : ℕ → X

variable {X : Type u} [MetricSpace X]

def Grid.point (g : Grid X) (i : ℕ) : ℝ := (i : ℝ) / g.count

structure Level (δ : ℕ → ℝ) (a b : X) (n : ℕ) (g : Grid X) : Prop where
  positive : 0 < g.count
  width : 0 < 1 / (g.count : ℝ) ∧ 1 / (g.count : ℝ) ≤ 1 / (2:ℝ)^n
  left : g.value 0 = a
  right : g.value g.count = b
  close : ∀ i, i < g.count → dist (g.value i) (g.value (i+1)) < δ n

structure Subdivision (ε : ℝ) (g h : Grid X) (k : ℕ) : Prop where
  links : 2 ≤ k
  count : h.count = g.count * k
  fixed : ∀ i, i ≤ g.count → h.point (i*k) = g.point i ∧ h.value (i*k) = g.value i
  near : ∀ i, i < g.count → ∀ j, j ≤ k →
    dist (h.value (i*k+j)) (g.value i) < ε ∧
    dist (h.value (i*k+j)) (g.value (i+1)) < ε

structure Mesh (r : ℝ) (δ : ℕ → ℝ) (a b : X) (g : ℕ → Grid X) : Prop where
  start : (g 0).count = 1
  level : ∀ n, Level δ a b n (g n)
  step : ∀ n, ∃ k, Subdivision (error r n) (g n) (g (n+1)) k

def Threshold (X : Type u) [MetricSpace X] (ε d : ℝ) : Prop :=
  0 < d ∧ d ≤ ε ∧ ∀ x y : X, dist x y < d →
    ∃ U : Set X, IsOpen U ∧ IsConnected U ∧ Metric.diam U < ε ∧ x ∈ U ∧ y ∈ U

def expected : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X]
    (r : ℝ), 0 < r → ∃ δ : ℕ → ℝ, (∀ n, Threshold X (error r n) (δ n)) ∧
      ∀ a b : X, dist a b < δ 0 → ∃ g, Mesh r δ a b g

end
end PC2D1.TOP01.PathMesh
