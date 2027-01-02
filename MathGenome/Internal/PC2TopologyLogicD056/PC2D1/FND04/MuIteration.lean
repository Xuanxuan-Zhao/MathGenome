import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuIteration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MuSemantics

namespace PC2D1.FND04.Mu

universe u

private theorem stage_le {α : Type u} [CompleteLattice α] (F : α →o α) (i : ℕ) :
    F^[i] ⊥ ≤ F.lfp := by
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (F.mono ih).trans F.map_lfp.le

/-- Before stabilization each step raises the rank. Apply also in the dual order. -/
private theorem bounded_iteration {α : Type u} [CompleteLattice α] (F : α →o α)
    (r : α → ℕ) (hr : StrictMono r) (k : ℕ) (hk : r F.lfp ≤ k) :
    F^[k] ⊥ = F.lfp := by
  have steps : ∀ i : ℕ, F^[i] ⊥ ≠ F.lfp → i ≤ r (F^[i] ⊥) := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro h
      have ne : F^[i] ⊥ ≠ F.lfp := by
        intro e
        apply h
        rw [Function.iterate_succ_apply', e, F.map_lfp]
      have strict : F^[i] ⊥ < F^[i+1] ⊥ := by
        apply lt_of_le_not_ge (F.monotone.monotone_iterate_of_le_map bot_le (Nat.le_succ i))
        intro back
        change F^[i.succ] ⊥ ≤ F^[i] ⊥ at back
        rw [Function.iterate_succ_apply'] at back
        exact ne (le_antisymm (stage_le F i) (F.lfp_le back))
      exact Nat.lt_of_le_of_lt (ih ne) (hr strict)
  by_contra h
  exact (Nat.not_lt_of_ge hk) (Nat.lt_of_le_of_lt (steps k h)
    (hr (lt_of_le_of_ne (stage_le F k) h)))

theorem finite_iteration (W : Type u) [Finite W] (F : Set W →o Set W)
    (k : ℕ) (hk : Nat.card W ≤ k) :
    F^[k] ∅ = F.lfp ∧ F^[k] Set.univ = F.gfp := by
  constructor
  · exact bounded_iteration F Set.ncard Set.ncard_strictMono k (F.lfp.ncard_le_card.trans hk)
  · exact bounded_iteration F.dual (fun S => (OrderDual.ofDual S)ᶜ.ncard)
      (fun _ _ h => Set.ncard_strictMono (compl_lt_compl_iff_lt.mpr h)) k
      (Set.ncard_le_card _ |>.trans hk)

theorem binder_iteration (M : Modal.Model.{u}) [Finite M.W] (A : Formula) (ρ : Env M)
    (x : Var) (k : ℕ) (hk : Nat.card M.W ≤ k) :
    let F := fun S => den M A (update M ρ x S)
    F^[k] ∅ = den M (.mu x A) ρ ∧ F^[k] Set.univ = den M (.nu x A) ρ :=
  finite_iteration M.W (bodyOp M A ρ x) k hk

theorem lfp_union (W : Type u) (F : Set W →o Set W)
    (hc : ∀ C : ℕ → Set W, Monotone C → F (⋃ i, C i) = ⋃ i, F (C i)) :
    F.lfp = ⋃ i : ℕ, F^[i] ∅ := by
  apply le_antisymm
  · apply F.lfp_le
    rw [hc (fun i => F^[i] ∅) (F.monotone.monotone_iterate_of_le_map bot_le)]
    apply Set.iUnion_subset
    intro i
    rw [← Function.iterate_succ_apply' F i ∅]
    exact Set.subset_iUnion (fun j : ℕ => F^[j] ∅) (i+1)
  · exact Set.iUnion_subset fun i => stage_le F i

theorem mu_union (M : Modal.Model.{u}) (A : Formula) (ρ : Env M) (x : Var) :
    let F := fun S => den M A (update M ρ x S)
    (∀ C : ℕ → Set M.W, Monotone C → F (⋃ i, C i) = ⋃ i, F (C i)) →
    den M (.mu x A) ρ = ⋃ i : ℕ, F^[i] ∅ :=
  lfp_union M.W (bodyOp M A ρ x)

end PC2D1.FND04.Mu
