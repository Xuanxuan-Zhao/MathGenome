import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.NetGraph

universe u

namespace Geo05

variable {X : Type u} [MetricSpace X]

/-- Distinct vertices of the net graph are adjacent within ambient distance `3 * r`. -/
def netGraph (r : ℝ) (V : Set X) : SimpleGraph V where
  Adj v w := v ≠ w ∧ dist v.val w.val ≤ 3 * r
  symm := ⟨fun v w h => ⟨Ne.symm h.1, (dist_comm v.val w.val) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem netGraph_adj {r : ℝ} {V : Set X} {v w : V} :
    (netGraph r V).Adj v w ↔ v ≠ w ∧ dist v.val w.val ≤ 3 * r :=
  Iff.rfl

/-- Shortest-walk distance, with each edge contributing one. It uses the
Mathlib convention of zero for unreachable pairs. -/
noncomputable def netGraphDist (r : ℝ) (V : Set X) (v w : V) : ℕ :=
  (netGraph r V).dist v w

theorem netGraphDist_eq_one_iff_adj {r : ℝ} {V : Set X} {v w : V} :
    netGraphDist r V v w = 1 ↔ (netGraph r V).Adj v w :=
  SimpleGraph.dist_eq_one_iff_adj

/-- The graph metric on the vertex copy of a connected net graph. -/
@[instance_reducible]
noncomputable def netGraphMetric (r : ℝ) (V : Set X) (h : (netGraph r V).Connected) :
    MetricSpace (NetGraphVertex r V) where
  dist v w := (netGraphDist r V v.vertex w.vertex : ℝ)
  dist_self v := by simp [netGraphDist]
  dist_comm v w :=
    congrArg (fun n : ℕ => (n : ℝ)) ((netGraph r V).dist_comm (u := v.vertex) (v := w.vertex))
  dist_triangle v w z := by
    rw [← Nat.cast_add, Nat.cast_le]
    exact h.dist_triangle
  eq_of_dist_eq_zero := by
    intro v w hvw
    have hzero : netGraphDist r V v.vertex w.vertex = 0 := Nat.cast_eq_zero.mp hvw
    have heq : v.vertex = w.vertex := h.dist_eq_zero_iff.mp hzero
    exact NetGraphVertex.mk.injEq v.vertex w.vertex ▸ heq

@[simp]
theorem netGraphMetric_dist {r : ℝ} {V : Set X} (h : (netGraph r V).Connected)
    (v w : NetGraphVertex r V) :
    letI := netGraphMetric r V h
    dist v w = (netGraphDist r V v.vertex w.vertex : ℝ) :=
  rfl

/-- The inclusion sends a graph vertex to the corresponding point of the ambient space. -/
def netGraphInclusion {Y : Type u} {r : ℝ} {V : Set Y} (v : NetGraphVertex r V) : Y :=
  v.vertex.val

end Geo05
