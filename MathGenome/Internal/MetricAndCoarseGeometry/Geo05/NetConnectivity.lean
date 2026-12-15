import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.NetGraph
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped NNReal
open unitInterval

namespace Geo05

universe u
variable {X : Type u} [MetricSpace X]

private theorem exists_net_vertex {r : ℝ≥0} {V : Set X}
    (hV : IsNet r Set.univ V) (x : X) :
    ∃ y : V, dist x y.val ≤ (r : ℝ) ∧ (x ∈ V → y.val = x) := by
  by_cases hx : x ∈ V
  · exact ⟨⟨x, hx⟩, by simp, fun _ => rfl⟩
  · obtain ⟨y, hy, hxy⟩ := isDenseWithin_iff.mp hV.2 x (Set.mem_univ x)
    exact ⟨⟨y, hy⟩, hxy, fun h => (hx h).elim⟩

/-- A chain of equal or adjacent pairs gives a walk by skipping equal steps. -/
private theorem exists_walk_of_chain {A : Type u} {G : SimpleGraph A} (a : ℕ → A)
    (n : ℕ) (ha : ∀ i < n, a i = a (i + 1) ∨ G.Adj (a i) (a (i + 1))) :
    ∃ p : G.Walk (a 0) (a n), p.length ≤ n := by
  induction n with
  | zero => exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih fun i hi => ha i (Nat.lt_trans hi (Nat.lt_succ_self n))
    rcases ha n (Nat.lt_succ_self n) with h | h
    · rw [← h]
      exact ⟨p, hp.trans (Nat.le_succ n)⟩
    · exact ⟨p.concat h, by simpa only [SimpleGraph.Walk.length_concat] using Nat.succ_le_succ hp⟩

private theorem exists_short_netGraph_walk {r : ℝ≥0} {V : Set X}
    (hX : Geodesic X) (hr : 0 < r) (hV : IsNet r Set.univ V) (v w : V) :
    ∃ p : (netGraph (r : ℝ) V).Walk v w,
      p.length ≤ ⌈dist v.val w.val / (r : ℝ)⌉₊ := by
  by_cases hvw : v = w
  · subst w
    exact ⟨.nil, Nat.zero_le _⟩
  have hd : 0 < dist v.val w.val := dist_pos.mpr (fun h => hvw (Subtype.ext h))
  have hr' : 0 < (r : ℝ) := hr
  let n := ⌈dist v.val w.val / (r : ℝ)⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hd hr')
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstep : dist v.val w.val / (n : ℝ) ≤ (r : ℝ) := by
    have hc : dist v.val w.val / (r : ℝ) ≤ (n : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hn', mul_comm]
    exact (div_le_iff₀ hr').mp hc
  obtain ⟨p⟩ := geodesic_iff_normalized.mp hX v.val w.val
  let t (i : ℕ) : I :=
    ⟨(↑(min i n) : ℝ) / (n : ℝ), by positivity,
      (div_le_one hn').mpr (Nat.cast_le.mpr (min_le_right i n))⟩
  have ht0 : t 0 = 0 := by
    apply Subtype.ext
    change (↑(min 0 n) : ℝ) / (n : ℝ) = 0
    simp
  have htn : t n = 1 := by
    apply Subtype.ext
    change (↑(min n n) : ℝ) / (n : ℝ) = 1
    simp [hn'.ne']
  have hdist (i : ℕ) (hi : i < n) :
      dist (p.val (t i)) (p.val (t (i + 1))) ≤ (r : ℝ) := by
    rw [p.property]
    change |(↑(min i n) : ℝ) / (n : ℝ) - (↑(min (i + 1) n) : ℝ) / (n : ℝ)| *
      dist v.val w.val ≤ (r : ℝ)
    rw [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi), ← sub_div,
      Nat.cast_succ, sub_add_cancel_left, abs_div, abs_neg, abs_one,
      abs_of_pos hn', one_div_mul_eq_div]
    exact hstep
  choose center hcenter hfix using exists_net_vertex hV
  let a (i : ℕ) : V := center (p.val (t i))
  have ha0 : a 0 = v := by
    apply Subtype.ext
    change (center (p.val (t 0))).val = v.val
    rw [ht0, p.val.source]
    exact hfix v.val v.property
  have han : a n = w := by
    apply Subtype.ext
    change (center (p.val (t n))).val = w.val
    rw [htn, p.val.target]
    exact hfix w.val w.property
  have ha (i : ℕ) (hi : i < n) :
      a i = a (i + 1) ∨ (netGraph (r : ℝ) V).Adj (a i) (a (i + 1)) := by
    by_cases heq : a i = a (i + 1)
    · exact Or.inl heq
    · refine Or.inr (netGraph_adj.mpr ⟨heq, ?_⟩)
      calc
        dist (a i).val (a (i + 1)).val ≤
            dist (a i).val (p.val (t i)) + dist (p.val (t i)) (p.val (t (i + 1))) +
              dist (p.val (t (i + 1))) (a (i + 1)).val := dist_triangle4 _ _ _ _
        _ ≤ 3 * (r : ℝ) := by
          rw [dist_comm (a i).val (p.val (t i))]
          have h₁ : dist (p.val (t i)) (a i).val ≤ (r : ℝ) := hcenter _
          have h₂ := hdist i hi
          have h₃ : dist (p.val (t (i + 1))) (a (i + 1)).val ≤ (r : ℝ) := hcenter _
          linarith
  have hwalk := exists_walk_of_chain a n ha
  rw [ha0, han] at hwalk
  exact hwalk

theorem netGraph_connected [Nonempty X] {r : ℝ≥0} {V : Set X}
    (hX : Geodesic X) (hr : 0 < r) (hV : IsNet r Set.univ V) :
    (netGraph (r : ℝ) V).Connected := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, _⟩ := exists_net_vertex hV x
  refine SimpleGraph.Connected.mk (nonempty := ⟨v⟩) (fun v w => ?_)
  obtain ⟨p, _⟩ := exists_short_netGraph_walk hX hr hV v w
  exact ⟨p⟩

theorem netGraphDist_le_ceil [Nonempty X] {r : ℝ≥0} {V : Set X}
    (hX : Geodesic X) (hr : 0 < r) (hV : IsNet r Set.univ V) (v w : V) :
    netGraphDist (r : ℝ) V v w ≤ ⌈dist v.val w.val / (r : ℝ)⌉₊ := by
  obtain ⟨p, hp⟩ := exists_short_netGraph_walk hX hr hV v w
  exact (SimpleGraph.dist_le p).trans hp

private theorem dist_le_three_mul_walk_length {r : ℝ} {V : Set X} {v w : V}
    (p : (netGraph r V).Walk v w) : dist v.val w.val ≤ 3 * r * (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    calc
      dist x.val z.val ≤ dist x.val y.val + dist y.val z.val := dist_triangle _ _ _
      _ ≤ 3 * r + 3 * r * (p.length : ℝ) := add_le_add (netGraph_adj.mp h).2 ih
      _ = 3 * r * ((SimpleGraph.Walk.cons h p).length : ℝ) := by
        simp [SimpleGraph.Walk.length_cons, mul_add, add_comm]

theorem dist_le_three_mul_netGraphDist {r : ℝ} {V : Set X}
    (h : (netGraph r V).Connected) (v w : V) :
    dist v.val w.val ≤ 3 * r * (netGraphDist r V v w : ℝ) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v w
  simpa only [netGraphDist, ← hp] using dist_le_three_mul_walk_length p

theorem mul_netGraphDist_sub_one_le_dist [Nonempty X] {r : ℝ≥0} {V : Set X}
    (hX : Geodesic X) (hr : 0 < r) (hV : IsNet r Set.univ V) (v w : V) :
    (r : ℝ) * ((netGraphDist (r : ℝ) V v w : ℝ) - 1) ≤ dist v.val w.val := by
  have hr' : 0 < (r : ℝ) := hr
  have hc := Nat.ceil_lt_add_one (div_nonneg (dist_nonneg (x := v.val) (y := w.val)) hr'.le)
  have hg : (netGraphDist (r : ℝ) V v w : ℝ) ≤
      (⌈dist v.val w.val / (r : ℝ)⌉₊ : ℝ) := Nat.cast_le.mpr (netGraphDist_le_ceil hX hr hV v w)
  rw [mul_comm, ← le_div_iff₀ hr']
  linarith

end Geo05
