import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OneCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.EraseBottom

namespace PC2D1.FND04.OneCut
open FirstOrder PC2D1.FND04.FOL Sequents Structural Finset
universe u v
variable {L : Language.{u,v}} {a x r s n : Nat} {A B C D : Pure L}
  {G H Γ Δ Ξ Λ : Context L}

theorem budget_step (r s : Nat) : budget r s + 1 ≤ budget r (s+1) := by
  cases r with
  | zero => simp [budget]
  | succ r =>
    change budget (r+1) s + 1 ≤ budget (r+1) s + s + 2 + _
    omega

theorem budget_ge (r s : Nat) : s + 1 ≤ budget r s := by
  induction s with
  | zero => cases r <;> simp [budget]
  | succ s ih => exact (Nat.succ_le_succ ih).trans (budget_step r s)

private theorem fixed (h : a ∉ A.fv) (t : Term L) : (A.subst (single a t)).Alpha A := by
  have e := SubProof.congruence A A (single a t) Language.Term.var rfl
    (fun z hz => Function.update_of_ne (show z ≠ a from fun eq => h (eq ▸ hz)) _ _)
  rwa [SubProof.identity] at e


-- A cover carrying an explicit destination for every possible principal.
-- No enumeration or choice of representatives of a finite set is needed.
private def MapCtx (σ : Nat → Term L) (Γ Ξ : Context L) :=
  ∀ ⦃A⦄, A ∈ Γ → {B // B ∈ Ξ ∧ (A.subst σ).Alpha B}

variable {σ : Nat → Term L}

open private moveLeaf quantify changeVar joinFresh addFresh from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_01
open Function Formula
local notation "V" => Language.Term.var

private theorem MapCtx.sound (f : MapCtx σ Γ Ξ) : Covers σ Γ Ξ :=
  fun _ h => ⟨_,(f h).property⟩

private def MapCtx.add [DecidableEq (Pure L)] (f : MapCtx σ Γ Ξ) (e : (A.subst σ).Alpha B) :
    MapCtx σ (insert A Γ) (insert B Ξ) := by
  intro F m
  by_cases eq : F = A
  · subst F
    exact ⟨B,mem_insert_self ..,e⟩
  obtain ⟨T,h,k⟩ := f ((mem_insert.mp m).resolve_left eq)
  exact ⟨T,mem_insert_of_mem h,k⟩

private def MapCtx.change (f : MapCtx σ Γ Ξ) (h : a ∉ params Γ) (b : Nat) :
    MapCtx (update σ a (V b)) Γ Ξ := by
  intro F m
  obtain ⟨T,k,e⟩ := f m
  exact ⟨T,k,changeVar e (fun g => h (mem_biUnion.mpr ⟨F,m,g⟩)) b⟩

private def inclusion (h : Γ ⊆ Ξ) : MapCtx V Γ Ξ :=
  fun A m => ⟨A,h m,by rw [SubProof.identity]; rfl⟩

private def newName (S T : Finset Nat) : {b // b ∉ S ∧ b ∉ T} :=
  ⟨(S ∪ T).sup id + 1, by
    have h : (S ∪ T).sup id + 1 ∉ S ∪ T :=
      fun m => Nat.not_succ_le_self _ (le_sup (f := id) m)
    simpa using h⟩

private def viewconj (h : ((Formula.conj A B).subst σ).Alpha D) :
    Σ u : Pure L, {v : Pure L // D = Formula.conj u v ∧ (A.subst σ).Alpha u ∧ (B.subst σ).Alpha v} := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.conj.injEq] at h
  exact ⟨_,_,rfl,h⟩

private def viewimp (h : ((Formula.imp A B).subst σ).Alpha D) :
    Σ u : Pure L, {v : Pure L // D = Formula.imp u v ∧ (A.subst σ).Alpha u ∧ (B.subst σ).Alpha v} := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.imp.injEq] at h
  exact ⟨_,_,rfl,h⟩

private def viewdisj (h : ((Formula.disj A B).subst σ).Alpha D) :
    Σ u : Pure L, {v : Pure L // D = Formula.disj u v ∧ (A.subst σ).Alpha u ∧ (B.subst σ).Alpha v} := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.disj.injEq] at h
  exact ⟨_,_,rfl,h⟩

private def viewall (h : ((Formula.all x B).subst σ).Alpha D) :
    Σ u : Nat, {v : Pure L // D = Formula.all u v ∧ (∀ t : Term L, ((B.inst x t).subst σ).Alpha (v.inst u (t.subst σ)))} := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.all.injEq,true_and] at h
  exact ⟨_,_,rfl,quantify h⟩

private def viewex (h : ((Formula.ex x B).subst σ).Alpha D) :
    Σ u : Nat, {v : Pure L // D = Formula.ex u v ∧ (∀ t : Term L, ((B.inst x t).subst σ).Alpha (v.inst u (t.subst σ)))} := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.ex.injEq,true_and] at h
  exact ⟨_,_,rfl,quantify h⟩
private def fixedCtx (h : a ∉ params G) (t : Term L) : MapCtx (single a t) G G :=
  fun F m => ⟨F,m,fixed (fun e => h (mem_biUnion.mpr ⟨F,m,e⟩)) t⟩

private theorem specializeVar (h : a ∉ A.fv.erase x) (t : Term L) :
    ((A.inst x (.var a)).subst (single a t)).Alpha (A.inst x t) := by
  unfold Formula.inst Formula.Alpha
  rw [show _ = _ from SubProof.composition A (single x (.var a)) (single a t)]
  apply SubProof.congruence A A _ _ rfl
  intro z hz
  by_cases e : z = x
  · simp [single,e,Language.Term.subst]
  have f : z ≠ a := fun eq => h (eq ▸ mem_erase.mpr ⟨e,hz⟩)
  simp [single,e,f,Language.Term.subst]

private theorem outside (h : a ∉ params G) (m : A ∈ G) : a ∉ A.fv :=
  fun e => h (mem_biUnion.mpr ⟨A,m,e⟩)

variable [DecidableEq (Pure L)]


-- Transport on cut-free trees. Compute the new rule labels and local
-- parameters, retaining the structural freshness invariant.
private def moveK {Γ Δ Ξ Λ : Context L} (p : LKFree Γ Δ) (σ : Nat → Term L) (S : Finset Nat)
    (l : MapCtx σ Γ Ξ) (r : MapCtx σ Δ Λ) :
    {q : LKFree Ξ Λ // q.height = p.height ∧ FreshList S (eigenK q)} := by
  match p with
  | .cut h _ _ _ => cases h
  | .leaf h =>
    exact ⟨.leaf (moveLeaf h l.sound r.sound),rfl,by simp [FreshList,eigenK]⟩
  | .conjL h p =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewconj g
    obtain ⟨w,hw,fw⟩ := moveK p σ S ((l.add e₂).add e₁) r
    exact ⟨.conjL m w, by simp only [LK.height,hw], fw⟩
  | .disjL h p q =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewdisj g
    obtain ⟨w,hw,fw⟩ := moveK p σ S (l.add e₁) r
    obtain ⟨z,hz,fz⟩ := moveK q σ (S ∪ (eigenK w).toFinset) (l.add e₂) r
    exact ⟨.disjL m w z, by simp only [LK.height,hw,hz], joinFresh fw fz⟩
  | .impL h p q =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewimp g
    obtain ⟨w,hw,fw⟩ := moveK p σ S l (r.add e₁)
    obtain ⟨z,hz,fz⟩ := moveK q σ (S ∪ (eigenK w).toFinset) (l.add e₂) r
    exact ⟨.impL m w z, by simp only [LK.height,hw,hz], joinFresh fw fz⟩
  | .allL h t p =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e⟩ := viewall g
    obtain ⟨w,hw,fw⟩ := moveK p σ S (l.add (e t)) r
    exact ⟨.allL m (t.subst σ) w, by simp only [LK.height,hw], fw⟩
  | .exL h a ha p =>
    obtain ⟨b,hb,fr⟩ := newName S (params Ξ ∪ params Λ)
    have ll := l.change (a := a) (fun m => ha (mem_union_left _ m)) b
    have rr := r.change (a := a) (fun m => ha (mem_union_right _ m)) b
    obtain ⟨T,m,g⟩ := ll h
    obtain ⟨u,v,rfl,e⟩ := viewex g
    specialize e (V a)
    simp only [Language.Term.subst,update_self] at e
    obtain ⟨w,hw,fw⟩ := moveK p (update σ a (V b)) (insert b S) (ll.add e) rr
    exact ⟨.exL m b fr w, by simp only [LK.height,hw], addFresh hb fw⟩
  | .conjR h p q =>
    obtain ⟨T,m,g⟩ := r h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewconj g
    obtain ⟨w,hw,fw⟩ := moveK p σ S l (r.add e₁)
    obtain ⟨z,hz,fz⟩ := moveK q σ (S ∪ (eigenK w).toFinset) l (r.add e₂)
    exact ⟨.conjR m w z, by simp only [LK.height,hw,hz], joinFresh fw fz⟩
  | .impR h p =>
    obtain ⟨T,m,g⟩ := r h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewimp g
    obtain ⟨w,hw,fw⟩ := moveK p σ S (l.add e₁) (r.add e₂)
    exact ⟨.impR m w, by simp only [LK.height,hw], fw⟩
  | .allR h a ha p =>
    obtain ⟨b,hb,fr⟩ := newName S (params Ξ ∪ params Λ)
    have ll := l.change (a := a) (fun m => ha (mem_union_left _ m)) b
    have rr := r.change (a := a) (fun m => ha (mem_union_right _ m)) b
    obtain ⟨T,m,g⟩ := rr h
    obtain ⟨u,v,rfl,e⟩ := viewall g
    specialize e (V a)
    simp only [Language.Term.subst,update_self] at e
    obtain ⟨w,hw,fw⟩ := moveK p (update σ a (V b)) (insert b S) ll (rr.add e)
    exact ⟨.allR m b fr w, by simp only [LK.height,hw], addFresh hb fw⟩
  | .exR h t p =>
    obtain ⟨T,m,g⟩ := r h
    obtain ⟨u,v,rfl,e⟩ := viewex g
    obtain ⟨w,hw,fw⟩ := moveK p σ S l (r.add (e t))
    exact ⟨.exR m (t.subst σ) w, by simp only [LK.height,hw], fw⟩
  | .disjR h p =>
    obtain ⟨T,m,g⟩ := r h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewdisj g
    obtain ⟨w,hw,fw⟩ := moveK p σ S l ((r.add e₂).add e₁)
    exact ⟨.disjR m w, by simp only [LK.height,hw], fw⟩
termination_by structural p

-- Transport on cut-free trees. Compute the new rule labels and local
-- parameters, retaining the structural freshness invariant.
private def moveJ {Γ Ξ : Context L} {C D : Pure L} (p : LJFree Γ C) (σ : Nat → Term L) (S : Finset Nat)
    (l : MapCtx σ Γ Ξ) (r : (C.subst σ).Alpha D) :
    {q : LJFree Ξ D // q.height = p.height ∧ FreshList S (eigenJ q)} := by
  match p with
  | .cut h _ _ _ => cases h
  | .leaf h =>
    exact ⟨.leaf (moveLeaf h l.sound (fun _ m => ⟨D,mem_singleton_self _, by rw [mem_singleton.mp m]; exact r⟩)),rfl,by simp [FreshList,eigenJ]⟩
  | .conjL h p =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewconj g
    obtain ⟨w,hw,fw⟩ := moveJ p σ S ((l.add e₂).add e₁) r
    exact ⟨.conjL m w, by simp only [LJ.height,hw], fw⟩
  | .disjL h p q =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewdisj g
    obtain ⟨w,hw,fw⟩ := moveJ p σ S (l.add e₁) r
    obtain ⟨z,hz,fz⟩ := moveJ q σ (S ∪ (eigenJ w).toFinset) (l.add e₂) r
    exact ⟨.disjL m w z, by simp only [LJ.height,hw,hz], joinFresh fw fz⟩
  | .impL h p q =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewimp g
    obtain ⟨w,hw,fw⟩ := moveJ p σ S l e₁
    obtain ⟨z,hz,fz⟩ := moveJ q σ (S ∪ (eigenJ w).toFinset) (l.add e₂) r
    exact ⟨.impL m w z, by simp only [LJ.height,hw,hz], joinFresh fw fz⟩
  | .allL h t p =>
    obtain ⟨T,m,g⟩ := l h
    obtain ⟨u,v,rfl,e⟩ := viewall g
    obtain ⟨w,hw,fw⟩ := moveJ p σ S (l.add (e t)) r
    exact ⟨.allL m (t.subst σ) w, by simp only [LJ.height,hw], fw⟩
  | .exL h a ha p =>
    obtain ⟨b,hb,fr⟩ := newName S (params Ξ ∪ D.fv)
    have ll := l.change (a := a) (fun m => ha (mem_union_left _ m)) b
    have rr := changeVar r (a := a) (fun m => ha (mem_union_right _ m)) b
    obtain ⟨T,m,g⟩ := ll h
    obtain ⟨u,v,rfl,e⟩ := viewex g
    specialize e (V a)
    simp only [Language.Term.subst,update_self] at e
    obtain ⟨w,hw,fw⟩ := moveJ p (update σ a (V b)) (insert b S) (ll.add e) rr
    exact ⟨.exL m b fr w, by simp only [LJ.height,hw], addFresh hb fw⟩
  | .conjR p q =>
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewconj r
    obtain ⟨w,hw,fw⟩ := moveJ p σ S l e₁
    obtain ⟨z,hz,fz⟩ := moveJ q σ (S ∪ (eigenJ w).toFinset) l e₂
    exact ⟨.conjR w z, by simp only [LJ.height,hw,hz], joinFresh fw fz⟩
  | .impR p =>
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewimp r
    obtain ⟨w,hw,fw⟩ := moveJ p σ S (l.add e₁) e₂
    exact ⟨.impR w, by simp only [LJ.height,hw], fw⟩
  | .allR a ha p =>
    obtain ⟨b,hb,fr⟩ := newName S (params Ξ ∪ D.fv)
    have ll := l.change (a := a) (fun m => ha (mem_union_left _ m)) b
    have rr := changeVar r (a := a) (fun m => ha (mem_union_right _ m)) b
    obtain ⟨u,v,rfl,e⟩ := viewall rr
    specialize e (V a)
    simp only [Language.Term.subst,update_self] at e
    obtain ⟨w,hw,fw⟩ := moveJ p (update σ a (V b)) (insert b S) ll e
    exact ⟨.allR b fr w, by simp only [LJ.height,hw], addFresh hb fw⟩
  | .exR t p =>
    obtain ⟨u,v,rfl,e⟩ := viewex r
    obtain ⟨w,hw,fw⟩ := moveJ p σ S l (e t)
    exact ⟨.exR (t.subst σ) w, by simp only [LJ.height,hw], fw⟩
  | .disjR₁ p =>
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewdisj r
    obtain ⟨w,hw,fw⟩ := moveJ p σ S l e₁
    exact ⟨.disjR₁ w, by simp only [LJ.height,hw], fw⟩
  | .disjR₂ p =>
    obtain ⟨u,v,rfl,e₁,e₂⟩ := viewdisj r
    obtain ⟨w,hw,fw⟩ := moveJ p σ S l e₂
    exact ⟨.disjR₂ w, by simp only [LJ.height,hw], fw⟩
termination_by structural p

private def liftK (p : LKFree Γ Δ) (S : Finset Nat) (l : Γ ⊆ Ξ) (r : Δ ⊆ Λ) :=
  moveK p V S (inclusion l) (inclusion r)

private def liftJ (p : LJFree Γ C) (S : Finset Nat) (l : Γ ⊆ Ξ) :=
  moveJ (D := C) p V S (inclusion l) (by rw [SubProof.identity]; rfl)

private abbrev K (n : Nat) (G H : Context L) := {p : LKFree G H // p.height ≤ n}
private abbrev J (n : Nat) (G : Context L) (C : Pure L) := {p : LJFree G C // p.height ≤ n}

-- P and Q describe the producer and consumer premises after clearing
-- cumulative copies. A fresh premise is available at every term by
-- height-preserving transport, including terms containing the old name.
private def PK (n : Nat) (G H : Context L) : Pure L → Type (max u v)
  | .conj A B => K n G (insert A H) × K n G (insert B H)
  | .disj A B => K n G (insert A (insert B H))
  | .imp A B => K n (insert A G) (insert B H)
  | .all x A => ∀ t, K n G (insert (A.inst x t) H)
  | .ex x A => Σ t : Term L, K n G (insert (A.inst x t) H)
  | _ => PEmpty

private def QK (n : Nat) (G H : Context L) : Pure L → Type (max u v)
  | .conj A B => K n (insert A (insert B G)) H
  | .disj A B => K n (insert A G) H × K n (insert B G) H
  | .imp A B => K n G (insert A H) × K n (insert B G) H
  | .all x A => Σ t : Term L, K n (insert (A.inst x t) G) H
  | .ex x A => ∀ t, K n (insert (A.inst x t) G) H
  | _ => PEmpty

private def PJ (n : Nat) (G : Context L) : Pure L → Type (max u v)
  | .conj A B => J n G A × J n G B
  | .disj A B => J n G A ⊕ J n G B
  | .imp A B => J n (insert A G) B
  | .all x A => ∀ t, J n G (A.inst x t)
  | .ex x A => Σ t : Term L, J n G (A.inst x t)
  | _ => PEmpty

private def QJ (n : Nat) (G : Context L) (C : Pure L) : Pure L → Type (max u v)
  | .conj A B => J n (insert A (insert B G)) C
  | .disj A B => J n (insert A G) C × J n (insert B G) C
  | .imp A B => J n G A × J n (insert B G) C
  | .all x A => Σ t : Term L, J n (insert (A.inst x t) G) C
  | .ex x A => ∀ t, J n (insert (A.inst x t) G) C
  | _ => PEmpty

private theorem slide (h : Γ ⊆ insert D G) (A : Pure L) :
    insert A Γ ⊆ insert D (insert A G) := by
  rw [Finset.insert_comm]
  exact insert_subset_insert _ h

private theorem grow (h : Γ ⊆ G) (A : Pure L) : Γ ⊆ insert A G :=
  h.trans (subset_insert ..)

omit [DecidableEq (Pure L)] in
private theorem sameCtx (G : Context L) : G ⊆ G := Finset.Subset.refl _


-- Each split either reconstructs the final sequent in one more step
-- or returns the premises of a principal inference. The recut argument
-- receives a strict height decrease even when an inserted component is D.
private def splitPK (p : LKFree G Δ)
    (sub : Δ ⊆ insert D H)
    (avoid : ∀ a ∈ eigenK p, a ∉ params G ∪ params H)
    (absent : D ∉ G)
    (recut : ∀ {U W} (F : Context L) (T : Context L) (w : LKFree U W),
      w.height < p.height → U ⊆ F → W ⊆ insert D T → G ⊆ F → H ⊆ T → K n F T) :
    K (n+1) G H ⊕ PK n G H D := by
  cases p with
  | cut h => cases h
  | leaf h =>
    left
    have cl : closes G H := by
      rcases h with h | ⟨A,m,e,l⟩
      · exact .inl h
      exact .inr ⟨A,m,e,(mem_insert.mp (sub l)).resolve_left (fun eq => absent (eq ▸ m))⟩
    exact ⟨.leaf cl, by simp [LK.height]⟩
  | @conjL _ _ A B h u =>
    have i := recut (insert A (insert B G)) H u (by simp only [LK.height]; omega)
      (insert_subset_insert A (insert_subset_insert B (sameCtx G))) sub (grow (grow (sameCtx G) B) A) (sameCtx H)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.conjL h w, by simp only [LK.height]; omega⟩
  | @disjL _ _ A B h u v =>
    have i := recut (insert A G) H u (by simp only [LK.height]; omega)
      (insert_subset_insert A (sameCtx G)) sub (grow (sameCtx G) A) (sameCtx H)
    have j := recut (insert B G) H v (by simp only [LK.height]; omega)
      (insert_subset_insert B (sameCtx G)) sub (grow (sameCtx G) B) (sameCtx H)
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.disjL h w z, by simp only [LK.height]; omega⟩
  | @impL _ _ A B h u v =>
    have i := recut G (insert A H) u (by simp only [LK.height]; omega)
      (sameCtx G) (slide sub A) (sameCtx G) (grow (sameCtx H) A)
    have j := recut (insert B G) H v (by simp only [LK.height]; omega)
      (insert_subset_insert B (sameCtx G)) sub (grow (sameCtx G) B) (sameCtx H)
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.impL h w z, by simp only [LK.height]; omega⟩
  | @allL _ _ x A h t u =>
    have i := recut (insert (A.inst x t) G) H u (by simp only [LK.height]; omega)
      (insert_subset_insert (A.inst x t) (sameCtx G)) sub (grow (sameCtx G) (A.inst x t)) (sameCtx H)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.allL h t w, by simp only [LK.height]; omega⟩
  | @exL _ _ x A h a fr u =>
    have fresh := avoid a (by simp [eigenK])
    have i := recut (insert (A.inst x (.var a)) G) H u (by simp only [LK.height]; omega)
      (insert_subset_insert (A.inst x (.var a)) (sameCtx G)) sub (grow (sameCtx G) (A.inst x (.var a))) (sameCtx H)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.exL h a fresh w, by simp only [LK.height]; omega⟩
  | @conjR _ _ A B h u v =>
    have i := recut G (insert A H) u (by simp only [LK.height]; omega)
      (sameCtx G) (slide sub A) (sameCtx G) (grow (sameCtx H) A)
    have j := recut G (insert B H) v (by simp only [LK.height]; omega)
      (sameCtx G) (slide sub B) (sameCtx G) (grow (sameCtx H) B)
    by_cases eq : Formula.conj A B = D
    · subst D
      right
      exact ⟨i,j⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.conjR h0 w z, by simp only [LK.height]; omega⟩
  | @disjR _ _ A B h u =>
    have i := recut G (insert A (insert B H)) u (by simp only [LK.height]; omega)
      (sameCtx G) (slide (slide sub B) A) (sameCtx G) (grow (grow (sameCtx H) B) A)
    by_cases eq : Formula.disj A B = D
    · subst D
      right
      exact i
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.disjR h0 w, by simp only [LK.height]; omega⟩
  | @impR _ _ A B h u =>
    have i := recut (insert A G) (insert B H) u (by simp only [LK.height]; omega)
      (insert_subset_insert A (sameCtx G)) (slide sub B) (grow (sameCtx G) A) (grow (sameCtx H) B)
    by_cases eq : Formula.imp A B = D
    · subst D
      right
      exact i
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.impR h0 w, by simp only [LK.height]; omega⟩
  | @allR _ _ x A h a fr u =>
    have fresh := avoid a (by simp [eigenK])
    have i := recut G (insert (A.inst x (.var a)) H) u (by simp only [LK.height]; omega)
      (sameCtx G) (slide sub (A.inst x (.var a))) (sameCtx G) (grow (sameCtx H) (A.inst x (.var a)))
    by_cases eq : Formula.all x A = D
    · subst D
      right
      intro t
      obtain ⟨w,e⟩ := i
      have fg := fun m => fresh (mem_union_left _ m)
      have fh := fun m => fresh (mem_union_right _ m)
      have fa : a ∉ A.fv.erase x := outside (fun m => fr (mem_union_right _ m)) h
      obtain ⟨v,ev,_⟩ := moveK w (single a t) ∅ (fixedCtx fg t) ((fixedCtx fh t).add (specializeVar fa t))
      exact ⟨v,ev.le.trans e⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.allR h0 a fresh w, by simp only [LK.height]; omega⟩
  | @exR _ _ x A h t u =>
    have i := recut G (insert (A.inst x t) H) u (by simp only [LK.height]; omega)
      (sameCtx G) (slide sub (A.inst x t)) (sameCtx G) (grow (sameCtx H) (A.inst x t))
    by_cases eq : Formula.ex x A = D
    · subst D
      right
      exact ⟨t,i⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.exR h0 t w, by simp only [LK.height]; omega⟩

private def splitQK (p : LKFree Γ H)
    (sub : Γ ⊆ insert D G)
    (avoid : ∀ a ∈ eigenK p, a ∉ params G ∪ params H)
    (absent : D ∉ H) (nb : D ≠ Formula.bot)
    (recut : ∀ {U W} (F : Context L) (T : Context L) (w : LKFree U W),
      w.height < p.height → U ⊆ insert D F → W ⊆ T → G ⊆ F → H ⊆ T → K n F T) :
    K (n+1) G H ⊕ QK n G H D := by
  cases p with
  | cut h => cases h
  | leaf h =>
    left
    have cl : closes G H := by
      rcases h with h | ⟨A,m,e,l⟩
      · exact .inl ((mem_insert.mp (sub h)).resolve_left (Ne.symm nb))
      exact .inr ⟨A,(mem_insert.mp (sub m)).resolve_left (fun eq => absent (eq ▸ l)),e,l⟩
    exact ⟨.leaf cl, by simp [LK.height]⟩
  | @conjL _ _ A B h u =>
    have i := recut (insert A (insert B G)) H u (by simp only [LK.height]; omega)
      (slide (slide sub B) A) (sameCtx H) (grow (grow (sameCtx G) B) A) (sameCtx H)
    by_cases eq : Formula.conj A B = D
    · subst D
      right
      exact i
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.conjL h0 w, by simp only [LK.height]; omega⟩
  | @disjL _ _ A B h u v =>
    have i := recut (insert A G) H u (by simp only [LK.height]; omega)
      (slide sub A) (sameCtx H) (grow (sameCtx G) A) (sameCtx H)
    have j := recut (insert B G) H v (by simp only [LK.height]; omega)
      (slide sub B) (sameCtx H) (grow (sameCtx G) B) (sameCtx H)
    by_cases eq : Formula.disj A B = D
    · subst D
      right
      exact ⟨i,j⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.disjL h0 w z, by simp only [LK.height]; omega⟩
  | @impL _ _ A B h u v =>
    have i := recut G (insert A H) u (by simp only [LK.height]; omega)
      sub (insert_subset_insert A (sameCtx H)) (sameCtx G) (grow (sameCtx H) A)
    have j := recut (insert B G) H v (by simp only [LK.height]; omega)
      (slide sub B) (sameCtx H) (grow (sameCtx G) B) (sameCtx H)
    by_cases eq : Formula.imp A B = D
    · subst D
      right
      exact ⟨i,j⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.impL h0 w z, by simp only [LK.height]; omega⟩
  | @allL _ _ x A h t u =>
    have i := recut (insert (A.inst x t) G) H u (by simp only [LK.height]; omega)
      (slide sub (A.inst x t)) (sameCtx H) (grow (sameCtx G) (A.inst x t)) (sameCtx H)
    by_cases eq : Formula.all x A = D
    · subst D
      right
      exact ⟨t,i⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.allL h0 t w, by simp only [LK.height]; omega⟩
  | @exL _ _ x A h a fr u =>
    have fresh := avoid a (by simp [eigenK])
    have i := recut (insert (A.inst x (.var a)) G) H u (by simp only [LK.height]; omega)
      (slide sub (A.inst x (.var a))) (sameCtx H) (grow (sameCtx G) (A.inst x (.var a))) (sameCtx H)
    by_cases eq : Formula.ex x A = D
    · subst D
      right
      intro t
      obtain ⟨w,e⟩ := i
      have fg := fun m => fresh (mem_union_left _ m)
      have fh := fun m => fresh (mem_union_right _ m)
      have fa : a ∉ A.fv.erase x := outside (fun m => fr (mem_union_left _ m)) h
      obtain ⟨v,ev,_⟩ := moveK w (single a t) ∅ ((fixedCtx fg t).add (specializeVar fa t)) (fixedCtx fh t)
      exact ⟨v,ev.le.trans e⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.exL h0 a fresh w, by simp only [LK.height]; omega⟩
  | @conjR _ _ A B h u v =>
    have i := recut G (insert A H) u (by simp only [LK.height]; omega)
      sub (insert_subset_insert A (sameCtx H)) (sameCtx G) (grow (sameCtx H) A)
    have j := recut G (insert B H) v (by simp only [LK.height]; omega)
      sub (insert_subset_insert B (sameCtx H)) (sameCtx G) (grow (sameCtx H) B)
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.conjR h w z, by simp only [LK.height]; omega⟩
  | @disjR _ _ A B h u =>
    have i := recut G (insert A (insert B H)) u (by simp only [LK.height]; omega)
      sub (insert_subset_insert A (insert_subset_insert B (sameCtx H))) (sameCtx G) (grow (grow (sameCtx H) B) A)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.disjR h w, by simp only [LK.height]; omega⟩
  | @impR _ _ A B h u =>
    have i := recut (insert A G) (insert B H) u (by simp only [LK.height]; omega)
      (slide sub A) (insert_subset_insert B (sameCtx H)) (grow (sameCtx G) A) (grow (sameCtx H) B)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.impR h w, by simp only [LK.height]; omega⟩
  | @allR _ _ x A h a fr u =>
    have fresh := avoid a (by simp [eigenK])
    have i := recut G (insert (A.inst x (.var a)) H) u (by simp only [LK.height]; omega)
      sub (insert_subset_insert (A.inst x (.var a)) (sameCtx H)) (sameCtx G) (grow (sameCtx H) (A.inst x (.var a)))
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.allR h a fresh w, by simp only [LK.height]; omega⟩
  | @exR _ _ x A h t u =>
    have i := recut G (insert (A.inst x t) H) u (by simp only [LK.height]; omega)
      sub (insert_subset_insert (A.inst x t) (sameCtx H)) (sameCtx G) (grow (sameCtx H) (A.inst x t))
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.exR h t w, by simp only [LK.height]; omega⟩

private def splitPJ (p : LJFree G D)
    (avoid : ∀ a ∈ eigenJ p, a ∉ params G ∪ C.fv)
    (absent : D ∉ G)
    (small : p.height ≤ n)
    (recut : ∀ {U} (F : Context L) (w : LJFree U D),
      w.height < p.height → U ⊆ F → G ⊆ F → J n F C) :
    J (n+1) G C ⊕ PJ n G D := by
  cases p with
  | cut h => cases h
  | leaf h =>
    left
    have cl : closes G {C} := by
      rcases h with h | ⟨A,m,e,l⟩
      · exact .inl h
      exact (absent ((mem_singleton.mp l) ▸ m)).elim
    exact ⟨.leaf cl, by simp [LJ.height]⟩
  | @conjL _ _ A B h u =>
    have i := recut (insert A (insert B G)) u (by simp only [LJ.height]; omega)
      (insert_subset_insert A (insert_subset_insert B (sameCtx G))) (grow (grow (sameCtx G) B) A)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.conjL h w, by simp only [LJ.height]; omega⟩
  | @disjL _ _ A B h u v =>
    have i := recut (insert A G) u (by simp only [LJ.height]; omega)
      (insert_subset_insert A (sameCtx G)) (grow (sameCtx G) A)
    have j := recut (insert B G) v (by simp only [LJ.height]; omega)
      (insert_subset_insert B (sameCtx G)) (grow (sameCtx G) B)
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.disjL h w z, by simp only [LJ.height]; omega⟩
  | @impL _ _ A B h u v =>
    have i : J n G A := ⟨u, by simp only [LJ.height] at small; omega⟩
    have j := recut (insert B G) v (by simp only [LJ.height]; omega)
      (insert_subset_insert B (sameCtx G)) (grow (sameCtx G) B)
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.impL h w z, by simp only [LJ.height]; omega⟩
  | @allL _ _ x A h t u =>
    have i := recut (insert (A.inst x t) G) u (by simp only [LJ.height]; omega)
      (insert_subset_insert (A.inst x t) (sameCtx G)) (grow (sameCtx G) (A.inst x t))
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.allL h t w, by simp only [LJ.height]; omega⟩
  | @exL _ x A _ h a fr u =>
    have fresh := avoid a (by simp [eigenJ])
    have i := recut (insert (A.inst x (.var a)) G) u (by simp only [LJ.height]; omega)
      (insert_subset_insert (A.inst x (.var a)) (sameCtx G)) (grow (sameCtx G) (A.inst x (.var a)))
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.exL h a fresh w, by simp only [LJ.height]; omega⟩
  | @conjR _ A B u v =>
    have i := (show J n G A from ⟨u, by simp only [LJ.height] at small; omega⟩)
    have j := (show J n G B from ⟨v, by simp only [LJ.height] at small; omega⟩)
    right
    exact ⟨i,j⟩
  | @impR _ A B u =>
    have i := (show J n (insert A G) B from ⟨u, by simp only [LJ.height] at small; omega⟩)
    right
    exact i
  | @allR _ x A a fr u =>
    have fresh := avoid a (by simp [eigenJ])
    have i := (show J n G (A.inst x (.var a)) from ⟨u, by simp only [LJ.height] at small; omega⟩)
    right
    intro t
    obtain ⟨w,e⟩ := i
    have fg := fun m => fresh (mem_union_left _ m)
    have fh := fun m => fresh (mem_union_right _ m)
    have fa : a ∉ A.fv.erase x := fun m => fr (mem_union_right _ m)
    obtain ⟨v,ev,_⟩ := moveJ w (single a t) ∅ (fixedCtx fg t) (specializeVar fa t)
    exact ⟨v,ev.le.trans e⟩
  | @exR _ x A t u =>
    have i := (show J n G (A.inst x t) from ⟨u, by simp only [LJ.height] at small; omega⟩)
    right
    exact ⟨t,i⟩
  | @disjR₁ _ A B u =>
    have i := (show J n G A from ⟨u, by simp only [LJ.height] at small; omega⟩)
    right
    exact .inl i
  | @disjR₂ _ A B u =>
    have i := (show J n G B from ⟨u, by simp only [LJ.height] at small; omega⟩)
    right
    exact .inr i

private def splitQJ (p : LJFree Γ C)
    (sub : Γ ⊆ insert D G)
    (avoid : ∀ a ∈ eigenJ p, a ∉ params G ∪ C.fv)
    (absent : D ≠ C) (nb : D ≠ Formula.bot)
    (recut : ∀ {U} (F : Context L) (T : Pure L) (w : LJFree U T),
      w.height < p.height → U ⊆ insert D F → G ⊆ F → J n F T) :
    J (n+1) G C ⊕ QJ n G C D := by
  cases p with
  | cut h => cases h
  | leaf h =>
    left
    have cl : closes G {C} := by
      rcases h with h | ⟨A,m,e,l⟩
      · exact .inl ((mem_insert.mp (sub h)).resolve_left (Ne.symm nb))
      exact .inr ⟨A,(mem_insert.mp (sub m)).resolve_left (fun eq => absent (eq.symm.trans (mem_singleton.mp l))),e,l⟩
    exact ⟨.leaf cl, by simp [LJ.height]⟩
  | @conjL _ _ A B h u =>
    have i := recut (insert A (insert B G)) C u (by simp only [LJ.height]; omega)
      (slide (slide sub B) A) (grow (grow (sameCtx G) B) A)
    by_cases eq : Formula.conj A B = D
    · subst D
      right
      exact i
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.conjL h0 w, by simp only [LJ.height]; omega⟩
  | @disjL _ _ A B h u v =>
    have i := recut (insert A G) C u (by simp only [LJ.height]; omega)
      (slide sub A) (grow (sameCtx G) A)
    have j := recut (insert B G) C v (by simp only [LJ.height]; omega)
      (slide sub B) (grow (sameCtx G) B)
    by_cases eq : Formula.disj A B = D
    · subst D
      right
      exact ⟨i,j⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.disjL h0 w z, by simp only [LJ.height]; omega⟩
  | @impL _ _ A B h u v =>
    have i := recut G A u (by simp only [LJ.height]; omega)
      sub (sameCtx G)
    have j := recut (insert B G) C v (by simp only [LJ.height]; omega)
      (slide sub B) (grow (sameCtx G) B)
    by_cases eq : Formula.imp A B = D
    · subst D
      right
      exact ⟨i,j⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.impL h0 w z, by simp only [LJ.height]; omega⟩
  | @allL _ _ x A h t u =>
    have i := recut (insert (A.inst x t) G) C u (by simp only [LJ.height]; omega)
      (slide sub (A.inst x t)) (grow (sameCtx G) (A.inst x t))
    by_cases eq : Formula.all x A = D
    · subst D
      right
      exact ⟨t,i⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.allL h0 t w, by simp only [LJ.height]; omega⟩
  | @exL _ x A _ h a fr u =>
    have fresh := avoid a (by simp [eigenJ])
    have i := recut (insert (A.inst x (.var a)) G) C u (by simp only [LJ.height]; omega)
      (slide sub (A.inst x (.var a))) (grow (sameCtx G) (A.inst x (.var a)))
    by_cases eq : Formula.ex x A = D
    · subst D
      right
      intro t
      obtain ⟨w,e⟩ := i
      have fg := fun m => fresh (mem_union_left _ m)
      have fh := fun m => fresh (mem_union_right _ m)
      have fa : a ∉ A.fv.erase x := outside (fun m => fr (mem_union_left _ m)) h
      obtain ⟨v,ev,_⟩ := moveJ w (single a t) ∅ ((fixedCtx fg t).add (specializeVar fa t)) (fixed fh t)
      exact ⟨v,ev.le.trans e⟩
    have h0 := (mem_insert.mp (sub h)).resolve_left eq
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.exL h0 a fresh w, by simp only [LJ.height]; omega⟩
  | @conjR _ A B u v =>
    have i := recut G A u (by simp only [LJ.height]; omega)
      sub (sameCtx G)
    have j := recut G B v (by simp only [LJ.height]; omega)
      sub (sameCtx G)
    left
    obtain ⟨w,hw⟩ := i
    obtain ⟨z,hz⟩ := j
    exact ⟨.conjR w z, by simp only [LJ.height]; omega⟩
  | @impR _ A B u =>
    have i := recut (insert A G) B u (by simp only [LJ.height]; omega)
      (slide sub A) (grow (sameCtx G) A)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.impR w, by simp only [LJ.height]; omega⟩
  | @allR _ x A a fr u =>
    have fresh := avoid a (by simp [eigenJ])
    have i := recut G (A.inst x (.var a)) u (by simp only [LJ.height]; omega)
      sub (sameCtx G)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.allR a fresh w, by simp only [LJ.height]; omega⟩
  | @exR _ x A t u =>
    have i := recut G (A.inst x t) u (by simp only [LJ.height]; omega)
      sub (sameCtx G)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.exR t w, by simp only [LJ.height]; omega⟩
  | @disjR₁ _ A B u =>
    have i := recut G A u (by simp only [LJ.height]; omega)
      sub (sameCtx G)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.disjR₁ w, by simp only [LJ.height]; omega⟩
  | @disjR₂ _ A B u =>
    have i := recut G B u (by simp only [LJ.height]; omega)
      sub (sameCtx G)
    left
    obtain ⟨w,hw⟩ := i
    exact ⟨.disjR₂ w, by simp only [LJ.height]; omega⟩

-- Allow any common weakening of the end contexts. This lets a second
-- lower-rank cut retain the side formulas introduced by the first.
private def GoodK (L : Language.{u,v}) [DecidableEq (Pure L)] (r s : Nat) :=
  ∀ {G H Γ Δ Ξ Λ : Context L} {D : Pure L} (p : LKFree Γ Δ) (q : LKFree Ξ Λ),
    D.rank ≤ r → p.height + q.height ≤ s →
    Γ ⊆ G → Δ ⊆ insert D H → Ξ ⊆ insert D G → Λ ⊆ H → K (budget r s) G H

private def GoodJ (L : Language.{u,v}) [DecidableEq (Pure L)] (r s : Nat) :=
  ∀ {G Γ Ξ : Context L} {D C : Pure L} (p : LJFree Γ D) (q : LJFree Ξ C),
    D.rank ≤ r → p.height + q.height ≤ s →
    Γ ⊆ G → Ξ ⊆ insert D G → J (budget r s) G C

private def lowerK {m l : Nat} (ih : GoodK L r s)
    (p : K m Γ Δ) (q : K l Ξ Λ) (hr : D.rank ≤ r) (hs : m + l ≤ s)
    (a : Γ ⊆ G) (b : Δ ⊆ insert D H) (c : Ξ ⊆ insert D G) (d : Λ ⊆ H) :
    K (budget r s) G H := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  exact ih p q hr (by omega) a b c d

private def lowerJ {m l : Nat} (ih : GoodJ L r s)
    (p : J m Γ D) (q : J l Ξ C) (hr : D.rank ≤ r) (hs : m + l ≤ s)
    (a : Γ ⊆ G) (c : Ξ ⊆ insert D G) : J (budget r s) G C := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  exact ih p q hr (by omega) a c

private def biggerK {m : Nat} (h : n ≤ m) (p : K n G H) : K m G H := by
  obtain ⟨p,e⟩ := p
  exact ⟨p,e.trans h⟩

private def biggerJ {m : Nat} (h : n ≤ m) (p : J n G C) : J m G C := by
  obtain ⟨p,e⟩ := p
  exact ⟨p,e.trans h⟩

-- Reserve 2u for the first height sum and u+v for the second.
-- A single instance cut also fits directly in the second allowance.
private def principalK (ih : ∀ t, GoodK L r t)
    (hr : D.rank ≤ r+1) (p : PK (budget (r+1) s) G H D)
    (q : QK (budget (r+1) s) G H D) : K (budget (r+1) (s+1)) G H := by
  let b := budget (r+1) s
  let u := b+s+2
  let v := budget r (2*u)
  have i : GoodK L r (2*u) := ih _
  have j : GoodK L r (u+v) := ih _
  have hv : 2*u+1 ≤ v := budget_ge _ _
  change K (u + budget r (u+v)) G H
  apply biggerK (Nat.le_add_left _ _)
  have h₁ : b+b ≤ 2*u := by unfold u; omega
  have h₂ : b+v ≤ u+v := by unfold u; omega
  have h₃ : v+b ≤ u+v := by omega
  have h₄ : b+b ≤ u+v := by omega
  cases D <;> simp only [Formula.rank] at hr <;> simp only [PK,QK] at p q <;> try contradiction
  case conj A B =>
    have w := lowerK i p.1 q (D := A) (by omega) h₁ (subset_insert B G)
      (sameCtx _) (sameCtx _) (sameCtx H)
    exact lowerK j p.2 w (D := B) (by omega) h₂ (sameCtx _) (sameCtx _) (sameCtx _) (sameCtx _)
  case disj A B =>
    have w := lowerK i p q.1 (D := A) (by omega) h₁ (sameCtx G)
      (sameCtx _) (sameCtx _) (subset_insert B H)
    exact lowerK j w q.2 (D := B) (by omega) h₃ (sameCtx _) (sameCtx _) (sameCtx _) (sameCtx _)
  case imp A B =>
    have w := lowerK i q.1 p (D := A) (by omega) h₁ (sameCtx G)
      (insert_subset_insert _ (subset_insert B H)) (sameCtx _) (sameCtx _)
    exact lowerK j w q.2 (D := B) (by omega) h₃ (sameCtx _) (sameCtx _) (sameCtx _) (sameCtx _)
  case all x A =>
    obtain ⟨t,w⟩ := q
    exact lowerK j (p t) w (D := A.inst x t) (by simp [Formula.inst,SubProof.rank]; omega)
      h₄ (sameCtx _) (sameCtx _) (sameCtx _) (sameCtx _)
  case ex x A =>
    obtain ⟨t,w⟩ := p
    exact lowerK j w (q t) (D := A.inst x t) (by simp [Formula.inst,SubProof.rank]; omega)
      h₄ (sameCtx _) (sameCtx _) (sameCtx _) (sameCtx _)

private def principalJ (ih : ∀ t, GoodJ L r t)
    (hr : D.rank ≤ r+1) (p : PJ (budget (r+1) s) G D)
    (q : QJ (budget (r+1) s) G C D) : J (budget (r+1) (s+1)) G C := by
  let b := budget (r+1) s
  let u := b+s+2
  let v := budget r (2*u)
  have i : GoodJ L r (2*u) := ih _
  have j : GoodJ L r (u+v) := ih _
  have hv : 2*u+1 ≤ v := budget_ge _ _
  change J (u + budget r (u+v)) G C
  apply biggerJ (Nat.le_add_left _ _)
  have h₁ : b+b ≤ 2*u := by unfold u; omega
  have h₂ : b+v ≤ u+v := by unfold u; omega
  have h₃ : v+b ≤ u+v := by omega
  have h₄ : b+b ≤ u+v := by omega
  cases D <;> simp only [Formula.rank] at hr <;> simp only [PJ,QJ] at p q <;> try contradiction
  case conj A B =>
    have w := lowerJ i p.1 q (by omega) h₁ (subset_insert B G) (sameCtx _)
    exact lowerJ j p.2 w (by omega) h₂ (sameCtx _) (sameCtx _)
  case disj A B =>
    rcases p with p|p
    · exact lowerJ j p q.1 (by omega) h₄ (sameCtx _) (sameCtx _)
    · exact lowerJ j p q.2 (by omega) h₄ (sameCtx _) (sameCtx _)
  case imp A B =>
    have w := lowerJ i q.1 p (by omega) h₁ (sameCtx G) (sameCtx _)
    exact lowerJ j w q.2 (by omega) h₃ (sameCtx _) (sameCtx _)
  case all x A =>
    obtain ⟨t,w⟩ := q
    exact lowerJ j (p t) w (by simp [Formula.inst,SubProof.rank]; omega) h₄ (sameCtx _) (sameCtx _)
  case ex x A =>
    obtain ⟨t,w⟩ := p
    exact lowerJ j w (q t) (by simp [Formula.inst,SubProof.rank]; omega) h₄ (sameCtx _) (sameCtx _)

private theorem zeroK (p : LKFree Γ Δ) (hp : p.height ≤ 0) : closes Γ Δ := by
  cases p with
  | leaf h => exact h
  | _ => simp [LK.height] at hp

private theorem zeroJ (p : LJFree Γ D) (hp : p.height ≤ 0) : closes Γ {D} := by
  cases p with
  | leaf h => exact h
  | _ => simp [LJ.height] at hp

private def buildK (r : Nat) (low : ∀ k, r = k+1 → ∀ t, GoodK L k t) (s : Nat) :
    GoodK L r s := by
  induction s with
  | zero =>
    intro G H Γ Δ Ξ Λ D p q hr hs l m o d
    have hg := budget_ge r 0
    by_cases mD : D ∈ G
    · obtain ⟨w,hw,_⟩ := liftK q ∅ (o.trans (insert_subset mD (sameCtx G))) d
      exact ⟨w, by omega⟩
    have cl : closes G H := by
      rcases zeroK p (by omega) with h | ⟨A,h,e,f⟩
      · exact .inl (l h)
      exact .inr ⟨A,l h,e,(mem_insert.mp (m f)).resolve_left (fun eq => mD (eq ▸ l h))⟩
    exact ⟨.leaf cl, by simp [LK.height]⟩
  | succ s ih =>
    intro G H Γ Δ Ξ Λ D p q hr hs l m o d
    obtain ⟨u,eu,fu⟩ := liftK p (params G ∪ params H) l m
    obtain ⟨v,ev,fv⟩ := liftK q (params G ∪ params H) o d
    have hg := budget_ge r (s+1)
    by_cases left : D ∈ G
    · obtain ⟨v,ev,_⟩ := liftK q ∅ (o.trans (insert_subset left (sameCtx G))) d
      exact ⟨v, by omega⟩
    by_cases right : D ∈ H
    · obtain ⟨u,eu,_⟩ := liftK p ∅ l (m.trans (insert_subset right (sameCtx H)))
      exact ⟨u, by omega⟩
    rcases splitPK (n := budget r s) u (sameCtx _) fu.2 left
      (fun F T w hw a b c e => ih w v hr (by omega) a b (insert_subset_insert D c) e)
      with doneP|P
    · exact biggerK (budget_step r s) doneP
    have nb : D ≠ Formula.bot := by
      intro e
      subst D
      cases P
    rcases splitQK (n := budget r s) v (sameCtx _) fv.2 right nb
      (fun F T w hw a b c e => ih u w hr (by omega) c (insert_subset_insert D e) a b)
      with doneQ|Q
    · exact biggerK (budget_step r s) doneQ
    cases r with
    | zero => cases D <;> simp [PK,Formula.rank] at hr P <;> contradiction
    | succ k => exact principalK (low k rfl) hr P Q

private def buildJ (r : Nat) (low : ∀ k, r = k+1 → ∀ t, GoodJ L k t) (s : Nat) :
    GoodJ L r s := by
  induction s with
  | zero =>
    intro G Γ Ξ D C p q hr hs l o
    have hg := budget_ge r 0
    by_cases mD : D ∈ G
    · obtain ⟨w,hw,_⟩ := liftJ q ∅ (o.trans (insert_subset mD (sameCtx G)))
      exact ⟨w, by omega⟩
    have cl : closes G {C} := by
      rcases zeroJ p (by omega) with h | ⟨A,h,e,f⟩
      · exact .inl (l h)
      exact (mD ((mem_singleton.mp f) ▸ l h)).elim
    exact ⟨.leaf cl, by simp [LJ.height]⟩
  | succ s ih =>
    intro G Γ Ξ D C p q hr hs l o
    obtain ⟨u,eu,fu⟩ := liftJ p (params G ∪ C.fv) l
    obtain ⟨v,ev,fv⟩ := liftJ q (params G ∪ C.fv) o
    have hg := budget_ge r (s+1)
    by_cases left : D ∈ G
    · obtain ⟨w,ew,_⟩ := liftJ q ∅ (o.trans (insert_subset left (sameCtx G)))
      exact ⟨w, by omega⟩
    by_cases right : D = C
    · subst C
      exact ⟨u, by omega⟩
    have small := budget_ge r s
    rcases splitPJ (n := budget r s) (C := C) u fu.2 left (by omega)
      (fun F w hw a c => ih w v hr (by omega) a (insert_subset_insert D c))
      with doneP|P
    · exact biggerJ (budget_step r s) doneP
    have nb : D ≠ Formula.bot := by
      intro e
      subst D
      cases P
    rcases splitQJ (n := budget r s) v (sameCtx _) fv.2 right nb
      (fun F T w hw a c => ih u w hr (by omega) c a)
      with doneQ|Q
    · exact biggerJ (budget_step r s) doneQ
    cases r with
    | zero => cases D <;> simp [PJ,Formula.rank] at hr P <;> contradiction
    | succ k => exact principalJ (low k rfl) hr P Q

private def allK (r : Nat) : ∀ s, GoodK L r s := by
  induction r with
  | zero => exact buildK 0 (by intro k e; cases e)
  | succ r ih => exact buildK _ (by intro k e; cases e; exact ih)

private def allJ (r : Nat) : ∀ s, GoodJ L r s := by
  induction r with
  | zero => exact buildJ 0 (by intro k e; cases e)
  | succ r ih => exact buildJ _ (by intro k e; cases e; exact ih)


/-- Compute a cut-free conclusion together with its height certificate. -/
def eliminateK {Γ Δ Ξ Λ : Context L} {D : Pure L} (p : LKFree Γ (insert D Δ)) (q : LKFree (insert D Ξ) Λ)
    (r s : Nat) (hr : D.rank ≤ r) (hs : p.height + q.height ≤ s) :
    {w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ) // w.height ≤ budget r s} :=
  allK r s p q hr hs subset_union_left (insert_subset_insert _ subset_union_left)
    (insert_subset_insert _ subset_union_right) subset_union_right

theorem cutK {Γ Δ Ξ Λ : Context L} {D : Pure L} (p : LKFree Γ (insert D Δ)) (q : LKFree (insert D Ξ) Λ)
    (r s : Nat) (hr : D.rank ≤ r) (hs : p.height + q.height ≤ s) :
    ∃ w : LKFree (Γ ∪ Ξ) (Δ ∪ Λ), w.height ≤ budget r s := by
  obtain ⟨w,h⟩ := eliminateK p q r s hr hs
  exact ⟨w,h⟩

theorem effectiveK : Expected.effectiveK.{u,v} := ⟨@eliminateK⟩

/-- Compute a cut-free conclusion together with its height certificate. -/
def eliminateJ {Γ Ξ : Context L} {D C : Pure L} (p : LJFree Γ D) (q : LJFree (insert D Ξ) C)
    (r s : Nat) (hr : D.rank ≤ r) (hs : p.height + q.height ≤ s) :
    {w : LJFree (Γ ∪ Ξ) C // w.height ≤ budget r s} :=
  allJ r s p q hr hs subset_union_left (insert_subset_insert _ subset_union_right)

theorem cutJ {Γ Ξ : Context L} {D C : Pure L} (p : LJFree Γ D) (q : LJFree (insert D Ξ) C)
    (r s : Nat) (hr : D.rank ≤ r) (hs : p.height + q.height ≤ s) :
    ∃ w : LJFree (Γ ∪ Ξ) C, w.height ≤ budget r s := by
  obtain ⟨w,h⟩ := eliminateJ p q r s hr hs
  exact ⟨w,h⟩

theorem effectiveJ : Expected.effectiveJ.{u,v} := ⟨@eliminateJ⟩

end PC2D1.FND04.OneCut
