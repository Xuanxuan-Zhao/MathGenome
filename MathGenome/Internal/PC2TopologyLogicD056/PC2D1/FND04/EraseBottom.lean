import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.EraseBottom
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_01

namespace PC2D1.FND04.EraseBottom
open FirstOrder PC2D1.FND04.FOL Sequents Structural
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)] {Γ Δ Λ : Context L}

/-- Allow bottom to stay when an immediate component requires it. -/
private def Retains (Δ Λ : Context L) : Prop :=
  Λ ⊆ Δ ∧ ∀ ⦃A⦄, A ∈ Δ → A ≠ Formula.bot → A ∈ Λ

private theorem Retains.add (r : Retains Δ Λ) (B : Pure L) :
    Retains (insert B Δ) (insert B Λ) := by
  refine ⟨Finset.insert_subset_insert B r.1, ?_⟩
  intro A h ne
  rcases Finset.mem_insert.mp h with e | m
  · exact Finset.mem_insert.mpr (.inl e)
  · exact Finset.mem_insert_of_mem (r.2 m ne)

omit [DecidableEq (Pure L)] in
private theorem Retains.fresh (r : Retains Δ Λ) {a : Nat}
    (h : a ∉ params Γ ∪ params Δ) : a ∉ params Γ ∪ params Λ := by
  intro m
  apply h
  rcases Finset.mem_union.mp m with l | k
  · exact Finset.mem_union_left _ l
  obtain ⟨A, ha, ha'⟩ := Finset.mem_biUnion.mp k
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, r.1 ha, ha'⟩)

private theorem retainK (p : LKFree Γ Δ) (r : Retains Δ Λ) :
    ∃ q : LKFree Γ Λ, q.height = p.height := by
  induction p generalizing Λ with
  | leaf h =>
    refine ⟨.leaf ?_, ?_⟩
    rcases h with h | ⟨A, l, e, m⟩
    · exact .inl h
    · exact .inr ⟨A, l, e, r.2 m (by intro eq; subst A; cases e)⟩
    · simp only [LK.height]
  | conjL h p ih =>
    obtain ⟨q, e⟩ := ih r
    exact ⟨.conjL h q, by simp only [LK.height, e]⟩
  | @conjR _ _ A B h p q i j =>
    obtain ⟨u, e⟩ := i (r.add A)
    obtain ⟨v, f⟩ := j (r.add B)
    exact ⟨.conjR (r.2 h (by simp)) u v, by simp only [LK.height, e, f]⟩
  | disjL h p q i j =>
    obtain ⟨u, e⟩ := i r
    obtain ⟨v, f⟩ := j r
    exact ⟨.disjL h u v, by simp only [LK.height, e, f]⟩
  | @disjR _ _ A B h p ih =>
    obtain ⟨q, e⟩ := ih ((r.add B).add A)
    exact ⟨.disjR (r.2 h (by simp)) q, by simp only [LK.height, e]⟩
  | @impL _ _ A B h p q i j =>
    obtain ⟨u, e⟩ := i (r.add A)
    obtain ⟨v, f⟩ := j r
    exact ⟨.impL h u v, by simp only [LK.height, e, f]⟩
  | @impR _ _ A B h p ih =>
    obtain ⟨q, e⟩ := ih (r.add B)
    exact ⟨.impR (r.2 h (by simp)) q, by simp only [LK.height, e]⟩
  | allL h t p ih =>
    obtain ⟨q, e⟩ := ih r
    exact ⟨.allL h t q, by simp only [LK.height, e]⟩
  | @allR _ _ x A h a fr p ih =>
    obtain ⟨q, e⟩ := ih (r.add (A.inst x (.var a)))
    exact ⟨.allR (r.2 h (by simp)) a (r.fresh fr) q, by simp only [LK.height, e]⟩
  | exL h a fr p ih =>
    obtain ⟨q, e⟩ := ih r
    exact ⟨.exL h a (r.fresh fr) q, by simp only [LK.height, e]⟩
  | @exR _ _ x A h t p ih =>
    obtain ⟨q, e⟩ := ih (r.add (A.inst x t))
    exact ⟨.exR (r.2 h (by simp)) t q, by simp only [LK.height, e]⟩
  | cut h => cases h

theorem eraseK (p : LKFree Γ (insert Formula.bot Δ)) :
    ∃ q : LKFree Γ Δ, q.height = p.height := by
  apply retainK p
  exact ⟨Finset.subset_insert _ _, fun _ m ne => (Finset.mem_insert.mp m).resolve_left ne⟩

private theorem replaceFresh {D : Pure L} (p : LJFree Γ D) (C : Pure L)
    (hd : D = Formula.bot) (avoid : ∀ a ∈ eigenJ p, a ∉ C.fv) :
    ∃ q : LJFree Γ C, q.height = p.height := by
  induction p with
  | leaf h =>
    refine ⟨.leaf (.inl ?_), ?_⟩
    · rcases h with h | ⟨A, _, e, m⟩
      · exact h
      rw [Finset.mem_singleton.mp m, hd] at e
      cases e
    · simp only [LJ.height]
  | conjL h p ih =>
    obtain ⟨q, e⟩ := ih hd (by simpa only [eigenJ] using avoid)
    exact ⟨.conjL h q, by simp only [LJ.height, e]⟩
  | disjL h p q i j =>
    simp only [eigenJ, List.mem_append] at avoid
    obtain ⟨u, e⟩ := i hd (fun a m => avoid a (.inl m))
    obtain ⟨v, f⟩ := j hd (fun a m => avoid a (.inr m))
    exact ⟨.disjL h u v, by simp only [LJ.height, e, f]⟩
  | impL h p q _ j =>
    simp only [eigenJ, List.mem_append] at avoid
    obtain ⟨v, f⟩ := j hd (fun a m => avoid a (.inr m))
    exact ⟨.impL h p v, by simp only [LJ.height, f]⟩
  | allL h t p ih =>
    obtain ⟨q, e⟩ := ih hd (by simpa only [eigenJ] using avoid)
    exact ⟨.allL h t q, by simp only [LJ.height, e]⟩
  | exL h a fr p ih =>
    simp only [eigenJ, List.mem_cons] at avoid
    obtain ⟨q, e⟩ := ih hd (fun b m => avoid b (.inr m))
    refine ⟨.exL h a ?_ q, ?_⟩
    · intro m
      exact (Finset.mem_union.mp m).elim
        (fun l => fr (Finset.mem_union_left _ l)) (avoid a (.inl rfl))
    · simp only [LJ.height, e]
  | cut h => cases h
  | _ => cases hd

theorem replaceJ (p : LJFree Γ Formula.bot) (C : Pure L) :
    ∃ q : LJFree Γ C, q.height = p.height := by
  obtain ⟨u, e, fresh⟩ := weakenJ (Ξ := Γ) p C.fv (Finset.Subset.refl _)
  obtain ⟨q, f⟩ := replaceFresh u C rfl fresh.2
  exact ⟨q, f.trans e⟩

end PC2D1.FND04.EraseBottom
