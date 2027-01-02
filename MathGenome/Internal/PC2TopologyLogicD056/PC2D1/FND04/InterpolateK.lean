import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InterpolateK
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_03

namespace PC2D1.FND04.InterpolateK
open FirstOrder FOL Sequents Partition
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
  {G D H E : Context L} {I J A B : Pure L}

private def Sol (G D H E : Context L) := ∃ I, LKInterpolant G D H E I

private theorem wk (p : LK true G D) (l : G ⊆ H) (r : D ⊆ E) :
    Nonempty (LK true H E) := by
  obtain ⟨q, _⟩ := Structural.weakenK p ∅ l r
  exact ⟨q⟩

local macro "inclK" : tactic =>
  `(tactic| (simp only [Finset.subset_iff, Finset.mem_insert]; grind))

private theorem swap (s : Sol G D H E) : Sol H E G D := by
  obtain ⟨I, ⟨p⟩, ⟨q⟩, v, f⟩ := s
  obtain ⟨q'⟩ := wk (H := insert I H) (E := insert .bot (insert I.neg E)) q
    (by inclK) (by inclK)
  obtain ⟨p'⟩ := wk (H := insert I.neg G) (E := insert I D) p (by inclK) (by inclK)
  refine ⟨I.neg, ⟨.impR (by simp [Formula.neg]) q'⟩,
    ⟨.impL (A := I) (B := .bot) (by simp [Formula.neg]) p'
      (.leaf (.inl (by simp)))⟩, ?_, ?_⟩
  · simp only [Formula.neg, V, Set.union_empty]
    rintro ⟨r,t⟩ h
    have k := v (a := (r,t.flip)) h
    have m : (r,t.flip.flip) ∈ U H E := k.2
    exact ⟨by cases t <;> exact m, k.1⟩
  · simpa [Formula.neg, Formula.fv, Finset.inter_comm] using f

private theorem selfInst (I : Pure L) (x : Nat) : I.inst x (.var x) = I := by
  simp [Formula.inst, single, SubProof.identity]

private theorem trim {I : Pure L} (p : LK true G (insert I D)) (q : LK true (insert I H) E)
    (v : V I ⊆ U G D ∩ reverseSigns (U H E)) : Sol G D H E := by
  by_cases h : I.fv ⊆ F G D ∩ F H E
  · exact ⟨I, ⟨p⟩, ⟨q⟩, v, h⟩
  obtain ⟨x,hx,bad⟩ := Finset.not_subset.mp h
  have lt := Finset.card_lt_card (Finset.erase_ssubset hx)
  by_cases a : x ∈ F G D
  · have b : x ∉ F H E := fun c => bad (Finset.mem_inter.mpr ⟨a,c⟩)
    let J := Formula.ex x I
    obtain ⟨p'⟩ := wk (H := G) (E := insert (I.inst x (.var x)) (insert J D)) p
      (by inclK) (by rw [selfInst]; inclK)
    obtain ⟨q'⟩ := wk (H := insert (I.inst x (.var x)) (insert J H)) (E := E) q
      (by rw [selfInst]; inclK) (by inclK)
    have fr : x ∉ params (insert J H) ∪ params E := by
      simp [F, params, J, Formula.fv, Finset.biUnion_insert] at b ⊢
      exact b
    exact trim (I := J) (.exR (x := x) (A := I) (by simp [J]) (.var x) p')
      (.exL (x := x) (A := I) (by simp [J]) x fr q') (by simpa [J,V] using v)
  · let J := Formula.all x I
    obtain ⟨p'⟩ := wk (H := G) (E := insert (I.inst x (.var x)) (insert J D)) p
      (by inclK) (by rw [selfInst]; inclK)
    obtain ⟨q'⟩ := wk (H := insert (I.inst x (.var x)) (insert J H)) (E := E) q
      (by rw [selfInst]; inclK) (by inclK)
    have fr : x ∉ params G ∪ params (insert J D) := by
      simp [F, params, J, Formula.fv, Finset.biUnion_insert] at a ⊢
      exact a
    exact trim (I := J) (.allR (x := x) (A := I) (by simp [J]) x fr p')
      (.allL (x := x) (A := I) (by simp [J]) (.var x) q') (by simpa [J,V] using v)
termination_by I.fv.card
decreasing_by all_goals simpa [J,Formula.fv] using lt

private theorem injectOr (p : LK true G (insert I D)) (h : I = A ∨ I = B) :
    Nonempty (LK true G (insert (A.disj B) D)) := by
  obtain ⟨p'⟩ := wk (H := G) (E := insert A (insert B (insert (A.disj B) D)))
    p (by inclK) (by inclK)
  exact ⟨.disjR (A := A) (B := B) (by simp) p'⟩

variable {G' D' G'' D'' : Context L}

private theorem one (s : Sol G' D' H E) (m : U G' D' ⊆ U G D)
    (rule : ∀ I : Pure L, I.fv ⊆ F H E → LK true G' (insert I D') →
      Nonempty (LK true G (insert I D))) : Sol G D H E := by
  obtain ⟨I, ⟨p⟩, ⟨q⟩, v, f⟩ := s
  obtain ⟨w⟩ := rule I (fun _ h => (Finset.mem_inter.mp (f h)).2) p
  exact trim w q fun _ h => ⟨m (v h).1, (v h).2⟩

private theorem two (s : Sol G' D' H E) (t : Sol G'' D'' H E)
    (m : U G' D' ⊆ U G D) (n : U G'' D'' ⊆ U G D)
    (rule : ∀ I : Pure L, LK true G' (insert I D') → LK true G'' (insert I D'') →
      Nonempty (LK true G (insert I D))) : Sol G D H E := by
  obtain ⟨I, ⟨p⟩, ⟨q⟩, v, _⟩ := s
  obtain ⟨J, ⟨r⟩, ⟨u⟩, z, _⟩ := t
  obtain ⟨p'⟩ := injectOr (A := I) (B := J) p (.inl rfl)
  obtain ⟨r'⟩ := injectOr (A := I) (B := J) r (.inr rfl)
  obtain ⟨w⟩ := rule _ p' r'
  obtain ⟨q'⟩ := wk (H := insert I (insert (I.disj J) H)) (E := E) q (by inclK) (by inclK)
  obtain ⟨u'⟩ := wk (H := insert J (insert (I.disj J) H)) (E := E) u (by inclK) (by inclK)
  refine trim w (.disjL (A := I) (B := J) (by simp) q' u') ?_
  rw [V]
  exact Set.union_subset (fun _ h => ⟨m (v h).1, (v h).2⟩)
    (fun _ h => ⟨n (z h).1, (z h).2⟩)

private theorem subV (A : Pure L) (σ : Nat → Term L) : V (A.subst σ) = V A := by
  induction A generalizing σ with
  | equal h => cases h
  | _ => simp_all [Formula.subst, V]

private theorem ctxIns (A : Pure L) (G : Context L) :
    contextV (insert A G) = V A ∪ contextV G := by
  ext p
  simp [contextV, or_and_right, exists_or]

private theorem within (h : A ∈ G) : V A ⊆ contextV G :=
  fun _ k => ⟨A,h,k⟩

private theorem flip2 (s : Sign) : s.flip.flip = s := by cases s <;> rfl

local macro "signK " h:ident : tactic =>
  `(tactic| (
    rintro ⟨r,t⟩ k
    have ft := flip2 t
    have w := @within _ _ _ _ _ $h
    simp only [U, ctxIns, Formula.inst, subV, V, reverseSigns, Set.mem_ofPred_eq,
      Set.mem_union, Set.subset_def] at k w ⊢
    grind))

private def Parts (Γ Δ : Context L) : Prop :=
  ∀ G D H E, Γ = G ∪ H → Δ = D ∪ E → Sol G D H E

variable {Γ Δ : Context L}

private theorem ownL (h : A ∈ Γ)
    (f : ∀ G D H E, Γ = G ∪ H → Δ = D ∪ E → A ∈ G → Sol G D H E) : Parts Γ Δ := by
  rintro G D H E rfl rfl
  rcases Finset.mem_union.mp h with a|a
  · exact f G D H E rfl rfl a
  · exact swap (f H E G D (Finset.union_comm ..) (Finset.union_comm ..) a)

private theorem ownR (h : A ∈ Δ)
    (f : ∀ G D H E, Γ = G ∪ H → Δ = D ∪ E → A ∈ D → Sol G D H E) : Parts Γ Δ := by
  rintro G D H E rfl rfl
  rcases Finset.mem_union.mp h with a|a
  · exact f G D H E rfl rfl a
  · exact swap (f H E G D (Finset.union_comm ..) (Finset.union_comm ..) a)

private theorem closed (h : closes G D) : Sol G D H E := by
  obtain ⟨p⟩ := wk (H := G) (E := insert .bot D) (LK.leaf (cuts := true) h)
    (by inclK) (by inclK)
  exact trim p (.leaf (.inl (by simp))) (by simp [V])

private theorem cross (h : A ∈ G) (a : atomic A = true) (b : A ∈ E) :
    Sol G D H E := by
  refine trim (I := A) (.leaf (.inr ⟨A,h,a,by simp⟩)) (.leaf (.inr ⟨A,by simp,a,b⟩)) ?_
  rintro ⟨r,t⟩ k
  refine ⟨Or.inl (within h k), Or.inr ?_⟩
  change (r,t.flip.flip) ∈ contextV E
  rw [flip2]
  exact within b k

private theorem base (h : closes Γ Δ) : Parts Γ Δ := by
  rintro G D H E rfl rfl
  rcases h with b | ⟨A,l,a,r⟩
  · rcases Finset.mem_union.mp b with m|m
    · exact closed (.inl m)
    · exact swap (closed (.inl m))
  · rcases Finset.mem_union.mp l with u|u <;> rcases Finset.mem_union.mp r with w|w
    · exact closed (.inr ⟨A,u,a,w⟩)
    · exact cross u a w
    · exact swap (cross u a w)
    · exact swap (closed (.inr ⟨A,u,a,w⟩))

private theorem leftImp (h : A.imp B ∈ Γ)
    (p : Parts Γ (insert A Δ)) (q : Parts (insert B Γ) Δ) : Parts Γ Δ := by
  apply ownL h
  rintro G D H E rfl rfl m
  refine two (p G (insert A D) H E rfl (by simp))
    (q (insert B G) D H E (by simp) rfl) (by signK m) (by signK m) ?_
  intro I u w
  rw [Finset.insert_comm] at u
  exact ⟨.impL m u w⟩

private theorem freshParts {a : Nat}
    (h : a ∉ params (G ∪ H) ∪ params (D ∪ E)) (f : I.fv ⊆ F H E) :
    a ∉ F G D ∧ a ∉ I.fv := by
  have b : a ∉ F G D ∧ a ∉ F H E := by
    simp only [F, params, Finset.union_biUnion, Finset.mem_union] at h ⊢
    grind
  exact ⟨b.1, fun k => b.2 (f k)⟩

private theorem freeParts (p : LKFree Γ Δ) : Parts Γ Δ := by
  induction p with
  | leaf h => exact base h
  | cut h => cases h
  | @conjL _ _ A B h _ ih =>
    apply ownL h
    rintro G D H E rfl rfl m
    refine one (ih (insert A (insert B G)) D H E (by simp) rfl) (by signK m) ?_
    intro I _ u
    exact ⟨.conjL m u⟩
  | @conjR _ _ A B h _ _ ih jh =>
    apply ownR h
    rintro G D H E rfl rfl m
    refine two (ih G (insert A D) H E rfl (by simp))
      (jh G (insert B D) H E rfl (by simp)) (by signK m) (by signK m) ?_
    intro I u w
    rw [Finset.insert_comm] at u w
    exact ⟨.conjR (Finset.mem_insert_of_mem m) u w⟩
  | @disjL _ _ A B h _ _ ih jh =>
    apply ownL h
    rintro G D H E rfl rfl m
    refine two (ih (insert A G) D H E (by simp) rfl)
      (jh (insert B G) D H E (by simp) rfl) (by signK m) (by signK m) ?_
    intro I u w
    exact ⟨.disjL m u w⟩
  | @disjR _ _ A B h _ ih =>
    apply ownR h
    rintro G D H E rfl rfl m
    refine one (ih G (insert A (insert B D)) H E rfl (by simp)) (by signK m) ?_
    intro I _ u
    rw [Finset.insert_comm I A, Finset.insert_comm I B] at u
    exact ⟨.disjR (Finset.mem_insert_of_mem m) u⟩
  | impL h _ _ ih jh => exact leftImp h ih jh
  | @impR _ _ A B h _ ih =>
    apply ownR h
    rintro G D H E rfl rfl m
    refine one (ih (insert A G) (insert B D) H E (by simp) (by simp)) (by signK m) ?_
    intro I _ u
    rw [Finset.insert_comm] at u
    exact ⟨.impR (Finset.mem_insert_of_mem m) u⟩
  | @allL _ _ x A h t _ ih =>
    apply ownL h
    rintro G D H E rfl rfl m
    refine one (ih (insert (A.inst x t) G) D H E (by simp) rfl) (by signK m) ?_
    intro I _ u
    exact ⟨.allL m t u⟩
  | @exR _ _ x A h t _ ih =>
    apply ownR h
    rintro G D H E rfl rfl m
    refine one (ih G (insert (A.inst x t) D) H E rfl (by simp)) (by signK m) ?_
    intro I _ u
    rw [Finset.insert_comm] at u
    exact ⟨.exR (Finset.mem_insert_of_mem m) t u⟩
  | @allR _ _ x A h a fr _ ih =>
    apply ownR h
    rintro G D H E rfl rfl m
    refine one (ih G (insert (A.inst x (.var a)) D) H E rfl (by simp)) (by signK m) ?_
    intro I f u
    rw [Finset.insert_comm] at u
    have b := freshParts fr f
    refine ⟨.allR (Finset.mem_insert_of_mem m) a ?_ u⟩
    simp only [F, params, Finset.biUnion_insert, Finset.mem_union] at b ⊢
    grind
  | @exL _ _ x A h a fr _ ih =>
    apply ownL h
    rintro G D H E rfl rfl m
    refine one (ih (insert (A.inst x (.var a)) G) D H E (by simp) rfl) (by signK m) ?_
    intro I f u
    have b := freshParts fr f
    refine ⟨.exL m a ?_ u⟩
    simp only [F, params, Finset.biUnion_insert, Finset.mem_union] at b ⊢
    grind

theorem interpolate (p : LK true Γ Δ) (G D H E : Context L)
    (h : LKPartition Γ Δ G D H E) : ∃ I, LKInterpolant G D H E I := by
  obtain ⟨w, _⟩ := CutElim.eliminateK p
  exact freeParts w G D H E h.1 h.2

end PC2D1.FND04.InterpolateK
