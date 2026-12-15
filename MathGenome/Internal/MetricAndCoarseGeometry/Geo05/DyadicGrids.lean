import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Intrinsic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coherent dyadic grids constructed by successive midpoint insertion. -/

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- Values on the dyadic grids of `[0,1]` have prescribed endpoints, agree under
refinement, and satisfy the distance bound with constant `L` at every level. -/
def IsCoherentDyadicGrid (x y : X) (L : ℝ) (p : (n : ℕ) → Fin (2 ^ n + 1) → X) : Prop :=
  (∀ n, p n 0 = x) ∧
  (∀ n, p n (Fin.last (2 ^ n)) = y) ∧
  (∀ n (i : Fin (2 ^ n + 1)),
    p (n + 1) ⟨2 * i.val, by
      rw [pow_succ]
      have := i.isLt
      omega⟩ = p n i) ∧
  (∀ n (i j : Fin (2 ^ n + 1)),
    dist (p n i) (p n j) ≤ L * |(i.val : ℝ) - (j.val : ℝ)| / (2 : ℝ) ^ n)

private def refineGrid (p middle : ℕ → X) (k : ℕ) : X :=
  if k % 2 = 0 then p (k / 2) else middle (k / 2)

omit [MetricSpace X] in
private theorem refineGrid_even (p middle : ℕ → X) (i : ℕ) :
    refineGrid p middle (2 * i) = p i := by
  have hmod : (2 * i) % 2 = 0 := by omega
  have hdiv : (2 * i) / 2 = i := by omega
  simp [refineGrid, hmod, hdiv]

omit [MetricSpace X] in
private theorem refineGrid_odd (p middle : ℕ → X) (i : ℕ) :
    refineGrid p middle (2 * i + 1) = middle i := by
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  have hdiv : (2 * i + 1) / 2 = i := by omega
  simp [refineGrid, hmod, hdiv]

private theorem dist_le_of_adjacent (q : ℕ → X) (c : ℝ) (N : ℕ)
    (h : ∀ k < N, dist (q k) (q (k + 1)) ≤ c) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ N) :
    dist (q i) (q j) ≤ ((j : ℝ) - (i : ℝ)) * c := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst i
      simp
    · have hdist := ih (by omega) (by omega)
      have hadj := h j (by omega)
      calc
        dist (q i) (q (j + 1)) ≤ dist (q i) (q j) + dist (q j) (q (j + 1)) :=
          dist_triangle _ _ _
        _ ≤ ((j : ℝ) - (i : ℝ)) * c + c := add_le_add hdist hadj
        _ = (((j + 1 : ℕ) : ℝ) - (i : ℝ)) * c := by push_cast; ring

private theorem exists_dyadicGrid_of_split {x y : X} {L : ℝ} (r : ℝ → ℝ → Prop)
    (hinit : r (dist x y) L)
    (hweak : ∀ {d b}, r d b → d ≤ b)
    (hsplit : ∀ (a b : X) (B : ℝ), r (dist a b) B →
      ∃ m : X, r (dist a m) (B / 2) ∧ r (dist m b) (B / 2)) :
    ∃ p : (n : ℕ) → Fin (2 ^ n + 1) → X, IsCoherentDyadicGrid x y L p ∧
      ∀ n i (hi : i < 2 ^ n),
        r (dist (p n ⟨i, by omega⟩) (p n ⟨i + 1, by omega⟩)) (L / (2 : ℝ) ^ n) := by
  classical
  have hex (a b : X) (B : ℝ) :
      ∃ m : X, r (dist a b) B → r (dist a m) (B / 2) ∧ r (dist m b) (B / 2) := by
    by_cases h : r (dist a b) B
    · obtain ⟨m, hm⟩ := hsplit a b B h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨a, fun hab => (h hab).elim⟩
  let midpoint (a b : X) (B : ℝ) : X := (hex a b B).choose
  have hmidpoint (a b : X) (B : ℝ) (h : r (dist a b) B) :
      r (dist a (midpoint a b B)) (B / 2) ∧ r (dist (midpoint a b B) b) (B / 2) :=
    (hex a b B).choose_spec h
  let q : ℕ → ℕ → X := Nat.rec (fun k => if k = 0 then x else y) (fun n grid =>
    refineGrid grid (fun k => midpoint (grid k) (grid (k + 1)) (L / (2 : ℝ) ^ n)))
  have heven (n i : ℕ) : q (n + 1) (2 * i) = q n i :=
    refineGrid_even _ _ _
  have hodd (n i : ℕ) :
      q (n + 1) (2 * i + 1) = midpoint (q n i) (q n (i + 1)) (L / (2 : ℝ) ^ n) :=
    refineGrid_odd _ _ _
  have hstart (n : ℕ) : q n 0 = x := by
    induction n with
    | zero => simp [q]
    | succ n ih => exact (heven n 0).trans ih
  have hend (n : ℕ) : q n (2 ^ n) = y := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      rw [pow_succ, Nat.mul_comm (2 ^ n), heven, ih]
  have hadj (n i : ℕ) (hi : i < 2 ^ n) :
      r (dist (q n i) (q n (i + 1))) (L / (2 : ℝ) ^ n) := by
    induction n generalizing i with
    | zero =>
      have : i = 0 := by simp at hi; omega
      subst i
      simpa [q] using hinit
    | succ n ih =>
      have hhalf : L / (2 : ℝ) ^ (n + 1) = (L / (2 : ℝ) ^ n) / 2 := by
        rw [pow_succ, div_mul_eq_div_div]
      rw [pow_succ] at hi
      have hk : i / 2 < 2 ^ n := by omega
      have hmid := hmidpoint _ _ _ (ih (i / 2) hk)
      rw [hhalf]
      by_cases h : i % 2 = 0
      · have hei : i = 2 * (i / 2) := by omega
        conv_lhs => rw [hei, heven, hodd]
        exact hmid.1
      · have hoi : i = 2 * (i / 2) + 1 := by omega
        have hei : i + 1 = 2 * (i / 2 + 1) := by omega
        rw [hei, heven]
        nth_rw 1 [hoi]
        rw [hodd]
        exact hmid.2
  let p (n : ℕ) (i : Fin (2 ^ n + 1)) : X := q n i.val
  refine ⟨p, ⟨fun n => by simpa [p] using hstart n, hend, fun n i => heven n i.val, ?_⟩, hadj⟩
  intro n i j
  have hbound (k : ℕ) (hk : k < 2 ^ n) :
      dist (q n k) (q n (k + 1)) ≤ L / (2 : ℝ) ^ n :=
    hweak (hadj n k hk)
  have hordered (a b : Fin (2 ^ n + 1)) (hab : a.val ≤ b.val) :
      dist (p n a) (p n b) ≤ L * ((b.val : ℝ) - (a.val : ℝ)) / (2 : ℝ) ^ n := by
    calc
      dist (p n a) (p n b) ≤ ((b.val : ℝ) - (a.val : ℝ)) * (L / (2 : ℝ) ^ n) :=
        dist_le_of_adjacent (q n) (L / (2 : ℝ) ^ n) (2 ^ n) hbound hab (Nat.le_of_lt_succ b.isLt)
      _ = L * ((b.val : ℝ) - (a.val : ℝ)) / (2 : ℝ) ^ n := by ring
  rcases le_total i.val j.val with hij | hji
  · have h : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hordered i j hij
  · have h : (j.val : ℝ) ≤ (i.val : ℝ) := Nat.cast_le.mpr hji
    rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hordered j i hji

/-- Approximate midpoints give coherent grids with strictly bounded adjacent distances. -/
theorem exists_dyadicGrid_of_approximateMidpoints {x y : X} {L : ℝ}
    (hmid : HasApproximateMidpoints X) (_hL : 0 ≤ L) (hxy : dist x y < L) :
    ∃ p : (n : ℕ) → Fin (2 ^ n + 1) → X, IsCoherentDyadicGrid x y L p ∧
      ∀ n i (hi : i < 2 ^ n),
        dist (p n ⟨i, by omega⟩) (p n ⟨i + 1, by omega⟩) < L / (2 : ℝ) ^ n := by
  refine exists_dyadicGrid_of_split (· < ·) hxy (fun h => h.le) ?_
  intro a b B h
  obtain ⟨m, _, ham, hmb⟩ := hmid a b ((B - dist a b) / 4) (by linarith)
  exact ⟨m, by linarith, by linarith⟩

/-- Exact midpoints give coherent grids, including when the initial bound is attained. -/
theorem exists_dyadicGrid_of_exactMidpoints {x y : X} {L : ℝ}
    (hmid : HasExactMidpoints X) (_hL : 0 ≤ L) (hxy : dist x y ≤ L) :
    ∃ p : (n : ℕ) → Fin (2 ^ n + 1) → X, IsCoherentDyadicGrid x y L p := by
  obtain ⟨p, hp, _⟩ := exists_dyadicGrid_of_split (· ≤ ·) hxy (fun h => h) (by
    intro a b B h
    obtain ⟨m, _, ham, hmb⟩ := hmid a b
    exact ⟨m, by linarith, by linarith⟩)
  exact ⟨p, hp⟩

end Geo05
