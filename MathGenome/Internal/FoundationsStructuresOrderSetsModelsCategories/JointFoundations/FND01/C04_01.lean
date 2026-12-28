import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C04_01

namespace JointFoundations.FND01.C04_01

theorem ordinaryToStrong (ordinary : Ordinary) : Strong := by
  intro P step n
  have below : ∀ k, ∀ m < k, P m := by
    apply ordinary (fun k => ∀ m < k, P m)
    · intro m hm
      exact False.elim (Nat.not_lt_zero m hm)
    · intro k ih m hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | rfl
      · exact ih m h
      · exact step _ ih
  exact step n (below n)

theorem strongToLeast (strong : Strong) : LeastElement := by
  intro S nonempty
  obtain ⟨k, hk⟩ := nonempty
  apply Classical.byContradiction
  intro noLeast
  have empty : ∀ n, ¬ S n := by
    apply strong (fun n => ¬ S n)
    intro n ih hn
    exact noLeast ⟨n, hn, fun m hm => Nat.le_of_not_gt (fun h => ih m h hm)⟩
  exact empty k hk

theorem leastToCounterexample (least : LeastElement) : LeastCounterexample := by
  intro P fails
  obtain ⟨n, hn, minimal⟩ := least (fun m => ¬ P m) fails
  exact ⟨n, hn, fun m h => Classical.byContradiction fun hm =>
    Nat.not_le_of_lt h (minimal m hm)⟩

theorem leastToOrdinary (least : LeastElement) : Ordinary := by
  intro P base step k
  apply Classical.byContradiction
  intro hk
  obtain ⟨n, hn, earlier⟩ := leastToCounterexample least P ⟨k, hk⟩
  cases n with
  | zero => exact hn base
  | succ m => exact hn (step m (earlier m (Nat.lt_succ_self m)))

theorem inductionCycle : (Ordinary → Strong) ∧ (Strong → LeastElement) ∧
    (LeastElement → Ordinary) ∧ LeastCounterexample := by
  have ordinary : Ordinary := fun P base step => Nat.rec (motive := P) base step
  exact ⟨ordinaryToStrong, strongToLeast, leastToOrdinary,
    leastToCounterexample (strongToLeast (ordinaryToStrong ordinary))⟩

end JointFoundations.FND01.C04_01
