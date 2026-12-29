import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GScanCost

namespace A056.GScanCost
open GScan

private theorem merge_bound (xs ys : List (E 2)) :
    mergeCost xs ys ≤ 3 * (xs.length + ys.length) := by
  induction xs generalizing ys with
  | nil => simp [mergeCost]
  | cons a xs ih =>
    induction ys with
    | nil => simp [mergeCost]
    | cons b ys j =>
      have h : lexCost a b ≤ 3 := by unfold lexCost; split_ifs <;> decide
      specialize ih (b :: ys)
      rw [mergeCost]
      simp only [List.length_cons] at ih j ⊢
      split <;> omega

theorem recurrence (xs : List (E 2)) (h : 2 ≤ xs.length) :
    let k := (xs.length + 1) / 2
    sortCost xs ≤ sortCost (xs.take k) + sortCost (xs.drop k) + 3 * xs.length := by
  intro k
  rw [sortCost, dite_eq_left h]
  apply Nat.add_le_add_left
  simpa only [sort, List.length_mergeSort, ← List.length_append, List.take_append_drop] using
    merge_bound (sort (xs.take k)) (sort (xs.drop k))

private theorem depth_bound (d : ℕ) (xs : List (E 2)) (h : xs.length ≤ 2^d) :
    sortCost xs ≤ 3 * xs.length * d := by
  induction d generalizing xs with
  | zero =>
    simp only [pow_zero] at h
    rw [sortCost, dite_eq_right (by omega)]
    exact Nat.zero_le _
  | succ d ih =>
    by_cases hn : 2 ≤ xs.length
    · rw [pow_succ] at h
      let k := (xs.length + 1) / 2
      have a := ih (xs.take k) (by simp only [List.length_take, k]; omega)
      have b := ih (xs.drop k) (by simp only [List.length_drop, k]; omega)
      refine (recurrence xs hn).trans ((Nat.add_le_add (Nat.add_le_add a b) (le_refl (3 * xs.length))).trans ?_)
      rw [← Nat.add_mul, ← Nat.mul_add, ← List.length_append, List.take_append_drop, Nat.mul_succ]
    · rw [sortCost, dite_eq_right hn]
      exact Nat.zero_le _

theorem sorting (xs : List (E 2)) :
    sortCost xs ≤ 3 * xs.length * Nat.clog 2 xs.length :=
  depth_bound _ xs (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem deduplication (xs : List (E 2)) :
    uniqueCost xs ≤ 2 * xs.length ∧ (unique xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [uniqueCost, unique]
  | cons a xs ih =>
    cases xs with
    | nil => simp [uniqueCost, unique]
    | cons b xs =>
      rw [uniqueCost, unique]
      simp only [List.length_cons] at ih ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

private theorem trim_bound (c : E 2) (s : List (E 2)) :
    trimCost c s + 8 * (trim c s).length ≤ 8 * s.length + 8 := by
  induction s with
  | nil => simp [trimCost, trim]
  | cons b s ih =>
    cases s with
    | nil => simp [trimCost, trim]
    | cons a s =>
      rw [trimCost, trim]
      simp only [List.length_cons] at ih ⊢
      split <;> (try simp only [List.length_cons]) <;> omega

theorem scanning (s xs : List (E 2)) :
    scanCost s xs + 8 * (xs.foldl push s).length ≤ 8 * s.length + 16 * xs.length := by
  induction xs generalizing s with
  | nil => simp [scanCost]
  | cons c xs ih =>
    specialize ih (push s c)
    have h := trim_bound c s
    rw [scanCost, List.foldl_cons]
    simp only [push, List.length_cons] at ih ⊢
    omega

theorem listBound (xs : List (E 2)) :
    cost xs ≤ 37 * xs.length * Nat.clog 2 (xs.length + 1) := by
  have h := sorting xs
  have q := deduplication (sort xs)
  have f := scanning [] (unique (sort xs))
  have r := scanning [] (unique (sort xs)).reverse
  have len : (sort xs).length = xs.length := by simp [sort]
  simp only [List.length_reverse, List.length_nil, len] at q f r
  have t := h.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (show xs.length ≤ xs.length + 1 by omega)))
  have extra : 34 * xs.length ≤ 34 * xs.length * Nat.clog 2 (xs.length + 1) := by
    by_cases hz : xs.length = 0
    · simp [hz]
    · exact Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide) (by omega))
  simp only [cost]
  rw [show 37 = 3 + 34 by decide, Nat.add_mul, Nat.add_mul]
  omega

theorem setBound (P : Set (E 2)) (n : ℕ) (_hP : P.Finite) (hn : P.ncard = n)
    (xs : List (E 2)) (hd : xs.Nodup) (he : {x | x ∈ xs} = P) :
    cost xs ≤ 37 * n * Nat.clog 2 (n + 1) := by
  classical
  have eq : (xs.toFinset : Set (E 2)) = P := by
    rw [← he]
    ext x
    simp
  rw [← eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hd] at hn
  rw [← hn]
  exact listBound xs

end A056.GScanCost
