import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.MetricSpace.Defs

universe u

namespace Geo05

/-- A copy of the vertices of the radius-`r` net graph, distinguished from the
subtype with its ambient metric. -/
structure NetGraphVertex {X : Type u} (r : ℝ) (V : Set X) where
  vertex : V

namespace NetGraphSpec

def graphType :=
  ∀ {X : Type u} [MetricSpace X], ℝ → (V : Set X) → SimpleGraph V

def graph : graphType.{u} := fun {_} _ r V =>
  { Adj := fun v w : V => v ≠ w ∧ dist v.val w.val ≤ 3 * r
    symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [dist_comm] using h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

def graphDistType :=
  ∀ {X : Type u} [MetricSpace X], ℝ → (V : Set X) → V → V → ℕ

noncomputable def graphDist : graphDistType.{u} :=
  fun {_} _ r V v w => (graph r V).dist v w

def metricType :=
  ∀ {X : Type u} [MetricSpace X] (r : ℝ) (V : Set X),
    (graph r V).Connected → MetricSpace (NetGraphVertex r V)

noncomputable def metric : metricType.{u} := fun {_} _ r V h =>
  { dist := fun v w => (graphDist r V v.vertex w.vertex : ℝ)
    dist_self := fun v => by simp only [graphDist, SimpleGraph.dist_self, Nat.cast_zero]
    dist_comm := fun v w => by rw [graphDist, graphDist, SimpleGraph.dist_comm]
    dist_triangle := fun v w z => by
      simpa only [graphDist, ← Nat.cast_add, Nat.cast_le] using
        (h.dist_triangle (u := v.vertex) (v := w.vertex) (w := z.vertex))
    eq_of_dist_eq_zero := by
      intro v w hvw
      have hzero : (graph r V).dist v.vertex w.vertex = 0 := by
        simpa only [graphDist, Nat.cast_eq_zero] using hvw
      have heq := h.dist_eq_zero_iff.mp hzero
      cases v
      cases w
      cases heq
      rfl }

def inclusionType :=
  ∀ {X : Type u} {r : ℝ} {V : Set X}, NetGraphVertex r V → X

def inclusion : inclusionType.{u} := fun v => v.vertex.val

def adjStatement : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} {V : Set X} {v w : V},
    (graph r V).Adj v w ↔ v ≠ w ∧ dist v.val w.val ≤ 3 * r

def edgeDistStatement : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} {V : Set X} {v w : V},
    graphDist r V v w = 1 ↔ (graph r V).Adj v w

def metricDistStatement : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} {V : Set X}
    (h : (graph r V).Connected) (v w : NetGraphVertex r V),
    letI := metric r V h
    dist v w = (graphDist r V v.vertex w.vertex : ℝ)

end NetGraphSpec
end Geo05
