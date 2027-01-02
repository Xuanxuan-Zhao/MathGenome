import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InterpolateJ
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_03

namespace PC2D1.FND04.InterpolateJ
open FirstOrder FOL Sequents Partition Finset
universe u v
variable {L : Language.{u,v}}
  {G H D : Context L} {A B C I J : Pure L} {S T : Set (SignedPredicate L)}

private theorem revRev (S : Set (SignedPredicate L)) :
    reverseSigns (reverseSigns S) = S := by
  ext ⟨p,s⟩
  cases s <;> rfl

private theorem revUnion (S T : Set (SignedPredicate L)) :
    reverseSigns (S ∪ T) = reverseSigns S ∪ reverseSigns T := rfl

private theorem vSub (A : Pure L) (σ : Nat → Term L) : V (A.subst σ) = V A := by
  induction A generalizing σ with
  | equal h => cases h
  | _ => simp_all [Formula.subst, V]

private theorem selfInst (I : Pure L) (x : Nat) : I.inst x (.var x) = I := by
  simp [Formula.inst, single, SubProof.identity]

private theorem both (s : V I ⊆ S) (t : V J ⊆ S) : V I ∪ V J ⊆ S :=
  Set.union_subset s t

private theorem bothRev (s : reverseSigns (V I) ⊆ S) (t : reverseSigns (V J) ⊆ S) :
    reverseSigns (V I ∪ V J) ⊆ S := Set.union_subset s t

variable [DecidableEq (Pure L)]

private theorem wk (p : LJ true G C) (h : G ⊆ H) : Nonempty (LJ true H C) := by
  obtain ⟨q,_⟩ := Structural.weakenJ p ∅ h
  exact ⟨q⟩

private theorem add (p : LJ true G C) (A : Pure L) : Nonempty (LJ true (insert A G) C) :=
  wk p (subset_insert ..)

/-- S and T bound occurrences viewed from the hypothesis side of each part. -/
private def Result (G H : Context L) (C : Pure L) (S T : Set (SignedPredicate L)) :=
  ∃ I : Pure L, Nonempty (LJ true G I) ∧ Nonempty (LJ true (insert I H) C) ∧
    V I ⊆ S ∧ reverseSigns (V I) ⊆ T ∧ I.fv ⊆ params G ∧ I.fv ⊆ params H ∪ C.fv

/-- Bind one excess parameter at a time. This also restores the bounds needed
for the next eigenvariable inference. -/
private theorem closeParams (p : LJ true G I) (q : LJ true (insert I H) C)
    (s : V I ⊆ S) (t : reverseSigns (V I) ⊆ T) : Result G H C S T := by
  induction I using (measure (fun i : Pure L => i.fv.card)).wf.induction with
  | h I ih =>
    change ∀ K : Pure L, K.fv.card < I.fv.card → _ at ih
    by_cases l : I.fv ⊆ params G
    · by_cases r : I.fv ⊆ params H ∪ C.fv
      · exact ⟨I,⟨p⟩,⟨q⟩,s,t,l,r⟩
      obtain ⟨x,hx,h⟩ := not_subset.mp r
      obtain ⟨q'⟩ := add q (.ex x I)
      rw [insert_comm] at q'
      refine ih (.ex x I) (by rw [Formula.fv]; exact card_erase_lt_of_mem hx)
        (.exR (.var x) (by rw [selfInst]; exact p))
        (.exL (mem_insert_self ..) x ?_ (by rw [selfInst]; exact q')) ?_ ?_
      · simpa [params, Formula.fv] using h
      · rwa [V]
      · rwa [V]
    obtain ⟨x,hx,h⟩ := not_subset.mp l
    obtain ⟨q'⟩ := add q (.all x I)
    rw [insert_comm] at q'
    refine ih (.all x I) (by rw [Formula.fv]; exact card_erase_lt_of_mem hx)
      (.allR x ?_ (by rw [selfInst]; exact p))
      (.allL (mem_insert_self ..) (.var x) (by rw [selfInst]; exact q')) ?_ ?_
    · simpa [Formula.fv] using h
    · rwa [V]
    · rwa [V]

private def Bound (G : Context L) (S : Set (SignedPredicate L)) :=
  ∀ ⦃A⦄, A ∈ G → V A ⊆ S

private theorem Bound.ins (g : Bound G S) (h : V A ⊆ S) : Bound (insert A G) S := by
  intro B hb
  rcases mem_insert.mp hb with rfl | k
  · exact h
  exact g k

private theorem pair₁ (p : LJ true (insert I H) C) (J : Pure L) :
    Nonempty (LJ true (insert (.conj I J) H) C) := by
  refine (wk p (H := insert I (insert J (insert (.conj I J) H))) ?_).elim
    fun q => ⟨.conjL (mem_insert_self ..) q⟩
  exact insert_subset_insert _ (Subset.trans (subset_insert ..) (subset_insert ..))

private theorem pair₂ (I : Pure L) (p : LJ true (insert J H) C) :
    Nonempty (LJ true (insert (.conj I J) H) C) := by
  refine (wk p (H := insert I (insert J (insert (.conj I J) H))) ?_).elim
    fun q => ⟨.conjL (mem_insert_self ..) q⟩
  exact Subset.trans (insert_subset_insert _ (subset_insert ..)) (subset_insert ..)

private theorem topCase (p : LJ true H C) (G : Context L) : Result G H C S T := by
  obtain ⟨q⟩ := add p Formula.top
  refine closeParams (.impR (.leaf (.inl (mem_insert_self ..)))) q ?_ ?_
  all_goals simp [V, reverseSigns]

set_option maxHeartbeats 1600000 in
private theorem interpolate (p : LJ false D C) :
    ∀ (G H : Context L) (S T : Set (SignedPredicate L)),
      D = G ∪ H → Bound G S → Bound H T → reverseSigns (V C) ⊆ T → Result G H C S T := by
  induction p with
  | @leaf D C h =>
    intro G H S T e g d c
    subst D
    rcases h with h | ⟨A,h,a,r⟩
    · rcases mem_union.mp h with h | h
      · refine closeParams (I := .bot) (.leaf (.inl h))
          (.leaf (.inl (mem_insert_self ..))) ?_ ?_
        all_goals simp [V, reverseSigns]
      exact topCase (.leaf (.inl h)) G
    obtain rfl := mem_singleton.mp r
    rcases mem_union.mp h with h | h
    · exact closeParams (.leaf (.inr ⟨A,h,a,mem_singleton_self _⟩))
        (.leaf (.inr ⟨A,mem_insert_self ..,a,mem_singleton_self _⟩)) (g h) c
    exact topCase (.leaf (.inr ⟨A,h,a,mem_singleton_self _⟩)) G
  | @conjL D C A B h _ ih =>
    intro G H S T e g d c
    subst D
    rcases mem_union.mp h with h | h
    · have b := g h
      rw [V, Set.union_subset_iff] at b
      obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih (insert A (insert B G)) H S T
        (by simp) ((g.ins b.2).ins b.1) d c
      exact closeParams (.conjL h p) q s t
    have b := d h
    rw [V, Set.union_subset_iff] at b
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G (insert A (insert B H)) S T
      (by simp) g ((d.ins b.2).ins b.1) c
    rw [insert_comm I A, insert_comm I B] at q
    exact closeParams p (.conjL (mem_insert_of_mem h) q) s t
  | @conjR D A B _ _ ih ik =>
    intro G H S T e g d c
    rw [V, revUnion, Set.union_subset_iff] at c
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G H S T e g d c.1
    obtain ⟨J,⟨u⟩,⟨w⟩,a,b,_⟩ := ik G H S T e g d c.2
    obtain ⟨q'⟩ := pair₁ q J
    obtain ⟨w'⟩ := pair₂ I w
    refine closeParams (.conjR p u) (.conjR q' w') ?_ ?_
    · rw [V]; exact both s a
    rw [V]; exact bothRev t b
  | cut h => cases h
  | @disjL D C A B h _ _ ih ik =>
    intro G H S T e g d c
    subst D
    rcases mem_union.mp h with h | h
    · have b := g h
      rw [V, Set.union_subset_iff] at b
      obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih (insert A G) H S T (by simp) (g.ins b.1) d c
      obtain ⟨J,⟨u⟩,⟨w⟩,m,n,_⟩ := ik (insert B G) H S T (by simp) (g.ins b.2) d c
      obtain ⟨q'⟩ := add q (.disj I J)
      obtain ⟨w'⟩ := add w (.disj I J)
      rw [insert_comm] at q' w'
      refine closeParams (.disjL h (.disjR₁ p) (.disjR₂ u))
        (.disjL (mem_insert_self ..) q' w') ?_ ?_
      · rw [V]; exact both s m
      rw [V]; exact bothRev t n
    have b := d h
    rw [V, Set.union_subset_iff] at b
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G (insert A H) S T (by simp) g (d.ins b.1) c
    obtain ⟨J,⟨u⟩,⟨w⟩,m,n,_⟩ := ik G (insert B H) S T (by simp) g (d.ins b.2) c
    obtain ⟨q'⟩ := pair₁ q J
    obtain ⟨w'⟩ := pair₂ I w
    rw [insert_comm] at q' w'
    refine closeParams (.conjR p u) (.disjL (mem_insert_of_mem h) q' w') ?_ ?_
    · rw [V]; exact both s m
    rw [V]; exact bothRev t n
  | disjR₁ _ ih =>
    intro G H S T e g d c
    rw [V, revUnion, Set.union_subset_iff] at c
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G H S T e g d c.1
    exact closeParams p (.disjR₁ q) s t
  | disjR₂ _ ih =>
    intro G H S T e g d c
    rw [V, revUnion, Set.union_subset_iff] at c
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G H S T e g d c.2
    exact closeParams p (.disjR₂ q) s t
  | @impR D A B _ ih =>
    intro G H S T e g d c
    subst D
    rw [V, revUnion, revRev, Set.union_subset_iff] at c
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G (insert A H) S T (by simp) g (d.ins c.1) c.2
    rw [insert_comm] at q
    exact closeParams p (.impR q) s t
  | @impL D C A B h _ _ ih ik =>
    intro G H S T e g d c
    subst D
    rcases mem_union.mp h with h | h
    · have b := g h
      rw [V, Set.union_subset_iff] at b
      -- The new target A belongs with G, so swap the two parts and sign bounds.
      obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih H G T S (union_comm G H) d g b.1
      obtain ⟨J,⟨u⟩,⟨w⟩,m,n,_⟩ := ik (insert B G) H S T (by simp) (g.ins b.2) d c
      obtain ⟨u'⟩ := add u I
      obtain ⟨p'⟩ := add p (.imp I J)
      obtain ⟨w'⟩ := add w (.imp I J)
      rw [insert_comm] at u' w'
      refine closeParams (.impR (.impL (mem_insert_of_mem h) q u'))
        (.impL (mem_insert_self ..) p' w') ?_ ?_
      · rw [V]; exact Set.union_subset t m
      rw [V, revUnion, revRev]; exact Set.union_subset s n
    have b := d h
    rw [V, Set.union_subset_iff] at b
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G H S T rfl g d b.1
    obtain ⟨J,⟨u⟩,⟨w⟩,m,n,_⟩ := ik G (insert B H) S T (by simp) g (d.ins b.2) c
    obtain ⟨q'⟩ := pair₁ q J
    obtain ⟨w'⟩ := pair₂ I w
    rw [insert_comm] at w'
    refine closeParams (.conjR p u) (.impL (mem_insert_of_mem h) q' w') ?_ ?_
    · rw [V]; exact both s m
    rw [V]; exact bothRev t n
  | @allL D C x A h z _ ih =>
    intro G H S T e g d c
    subst D
    rcases mem_union.mp h with h | h
    · have b := g h
      rw [V] at b
      obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih (insert (A.inst x z) G) H S T (by simp)
        (g.ins (by rw [Formula.inst,vSub]; exact b)) d c
      exact closeParams (.allL h z p) q s t
    have b := d h
    rw [V] at b
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G (insert (A.inst x z) H) S T (by simp)
      g (d.ins (by rw [Formula.inst,vSub]; exact b)) c
    rw [insert_comm] at q
    exact closeParams p (.allL (mem_insert_of_mem h) z q) s t
  | exR z _ ih =>
    intro G H S T e g d c
    rw [V] at c
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_⟩ := ih G H S T e g d (by rw [Formula.inst,vSub]; exact c)
    exact closeParams p (.exR z q) s t
  | @allR D x A a fresh _ ih =>
    intro G H S T e g d c
    subst D
    rw [V] at c
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,l,_⟩ := ih G H S T rfl g d (by rw [Formula.inst,vSub]; exact c)
    refine closeParams p (.allR a ?_ q) s t
    simp only [params, union_biUnion, biUnion_insert, mem_union] at fresh ⊢
    exact fun h => fresh (h.imp_left (fun k => k.imp_left (fun m => l m)))
  | @exL D x A C h a fresh _ ih =>
    intro G H S T e g d c
    subst D
    simp only [params, union_biUnion, mem_union] at fresh
    rcases mem_union.mp h with h | h
    · have b := g h
      rw [V] at b
      obtain ⟨I,⟨p⟩,⟨q⟩,s,t,_,r⟩ := ih (insert (A.inst x (.var a)) G) H S T (by simp)
        (g.ins (by rw [Formula.inst,vSub]; exact b)) d c
      refine closeParams (.exL h a ?_ p) q s t
      rw [mem_union]
      rintro (k|k)
      · exact fresh (.inl (.inl k))
      exact fresh ((mem_union.mp (r k)).imp_left Or.inr)
    have b := d h
    rw [V] at b
    obtain ⟨I,⟨p⟩,⟨q⟩,s,t,l,_⟩ := ih G (insert (A.inst x (.var a)) H) S T (by simp)
      g (d.ins (by rw [Formula.inst,vSub]; exact b)) c
    rw [insert_comm] at q
    refine closeParams p (.exL (mem_insert_of_mem h) a ?_ q) s t
    simp only [params, biUnion_insert, mem_union]
    exact fun h => fresh (h.imp_left (fun k => k.imp_left (fun m => l m)))

theorem signedInterpolation {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
    {Γ : Context L} {C : Pure L} (p : Nonempty (LJ true Γ C))
    (G H : Context L) (h : LJPartition Γ C G H) : ∃ I, LJInterpolant G H C I := by
  obtain ⟨p⟩ := p
  obtain ⟨q,_⟩ := CutElim.eliminateJ p
  have g : Bound G (U G ∅) := fun A m _ k => Or.inl ⟨A,m,k⟩
  have d : Bound H (U H {C}) := fun A m _ k => Or.inl ⟨A,m,k⟩
  have c : reverseSigns (V C) ⊆ U H {C} :=
    fun _ k => Or.inr ⟨C,mem_singleton_self _,k⟩
  obtain ⟨I,r,w,s,t,l,b⟩ := interpolate q G H _ _ h.1 g d c
  refine ⟨I,r,w,Set.subset_inter s ?_,?_⟩
  · rw [← revRev (V I)]
    exact fun _ k => t k
  simpa [F, params, Finset.subset_inter_iff] using And.intro l b

end PC2D1.FND04.InterpolateJ
