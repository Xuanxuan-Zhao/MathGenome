import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Structural
open FirstOrder PC2D1.FND04.FOL Sequents Formula Function
open private shift consCode relCons from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
universe u v
variable {L : Language.{u,v}}
local notation "V" => Language.Term.var

private theorem matchTerm (r s : Term L) (σ τ : Nat → Term L) (I J U W : List Nat)
    (h : r.relabel (leafCode I) = s.relabel (leafCode J))
    (k : ∀ i ∈ r.varFinset, ∀ j ∈ s.varFinset, leafCode I i = leafCode J j →
      (σ i).relabel (leafCode U) = (τ j).relabel (leafCode W)) :
    (r.subst σ).relabel (leafCode U) = (s.subst τ).relabel (leafCode W) := by
  induction r generalizing s with
  | var i =>
    cases s with
    | var j => exact k i (by simp) j (by simp) (by simpa using h)
    | func => simp at h
  | func f ts ih =>
    cases s with
    | var => simp at h
    | func g us =>
      simp only [Language.Term.relabel] at h
      injection h with e he ht
      subst e
      cases he
      have hh := eq_of_heq ht
      simp only [Language.Term.subst, Language.Term.relabel]
      congr 1
      funext n
      exact ih n _ (congrFun hh n) fun i hi j hj => k i (by simp; exact ⟨n,hi⟩)
        j (by simp; exact ⟨n,hj⟩)

private theorem matchBody (a b : Pure L) (σ τ : Nat → Term L) (I J U W : List Nat)
    (h : a.alphaCode I = b.alphaCode J)
    (k : ∀ i ∈ a.fv, ∀ j ∈ b.fv, leafCode I i = leafCode J j →
      (σ i).relabel (leafCode U) = (τ j).relabel (leafCode W)) :
    (a.subst σ).alphaCode U = (b.subst τ).alphaCode W := by
  induction a generalizing b σ τ I J U W with
  | equal he => contradiction
  | bot => cases b <;> simp_all [alphaCode,subst]
  | atom r ts =>
    cases b <;> simp only [alphaCode, reduceCtorEq] at h
    case atom s us =>
      injection h with e he ht
      subst e
      cases he
      have hh := eq_of_heq ht
      simp only [subst,alphaCode]
      congr 1
      funext n
      exact matchTerm _ _ _ _ I J _ _ (congrFun hh n) fun i hi j hj =>
        k i (by simp [fv]; exact ⟨n,hi⟩) j (by simp [fv]; exact ⟨n,hj⟩)
  | conj a d ia id | disj a d ia id | imp a d ia id =>
    cases b <;> simp only [alphaCode, reduceCtorEq, conj.injEq, disj.injEq, imp.injEq] at h
    simp only [subst,alphaCode,conj.injEq,disj.injEq,imp.injEq]
    exact ⟨ia _ σ τ I J U W h.1 (fun i hi j hj => k i (Finset.mem_union_left _ hi)
      j (Finset.mem_union_left _ hj)), id _ σ τ I J U W h.2 (fun i hi j hj =>
        k i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj))⟩
  | all x a ih | ex x a ih =>
    cases b <;> simp only [alphaCode, reduceCtorEq, all.injEq, ex.injEq, true_and] at h
    rename_i y b
    simp only [subst,alphaCode,all.injEq,ex.injEq,true_and]
    apply ih _ _ _ _ _ _ _ h
    intro i hi j hj eq
    by_cases ix : i = x <;> by_cases jy : j = y
    · simp [ix,jy,leafCode]
    · rw [consCode J jy, ix] at eq
      simp [leafCode,shift] at eq
      split_ifs at eq <;> omega
    · rw [consCode I ix, jy] at eq
      simp [leafCode,shift] at eq
      split_ifs at eq <;> omega
    rw [consCode I ix, consCode J jy] at eq
    have inj : Injective shift := by
      intro m n e
      unfold shift at e
      split_ifs at e <;> omega
    have hi' := Finset.mem_erase.mpr ⟨ix,hi⟩
    have hj' := Finset.mem_erase.mpr ⟨jy,hj⟩
    rw [update_of_ne ix, update_of_ne jy, relCons _ _ _ (SubProof.fresh a x σ i hi'),
      relCons _ _ _ (SubProof.fresh b y τ j hj'), k i hi' j hj' (inj eq)]

private theorem opening {a b : Pure L} {x y : Nat}
    (h : a.alphaCode [x] = b.alphaCode [y]) (t : Term L) :
    (a.inst x t).Alpha (b.inst y t) := by
  apply matchBody _ _ _ _ _ _ _ _ h
  intro i _ j _ e
  by_cases hi : i = x <;> by_cases hj : j = y
  · simp [single,hi,hj]
  · simp [leafCode,hi,hj] at e; omega
  · simp [leafCode,hi,hj] at e
  · simp [leafCode,hi,hj] at e
    subst j; simp [single,hi,hj]

variable {σ : Nat → Term L} {A B C D : Pure L} {x y a : Nat}

private theorem quantify
    (h : (A.subst (update σ x (V (A.binderName x σ)))).alphaCode [A.binderName x σ] =
      B.alphaCode [y]) (t : Term L) :
    ((A.inst x t).subst σ).Alpha (B.inst y (t.subst σ)) :=
  Eq.trans (SubProof.commute A x _ t σ (SubProof.fresh A x σ)) (opening h _)

private theorem changeVar (h : (A.subst σ).Alpha B) (ha : a ∉ A.fv) (b : Nat) :
    (A.subst (update σ a (V b))).Alpha B :=
  Eq.trans (SubProof.congruence A A _ σ rfl (fun i hi =>
    update_of_ne (fun (e : i = a) => ha (e ▸ hi)) _ _)) h

private theorem chooseFresh (S T : Finset Nat) : ∃ b, b ∉ S ∧ b ∉ T := by
  let U := S ∪ T
  have h : U.sup id + 1 ∉ U := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := id) hm)
  exact ⟨_,fun e => h (Finset.mem_union_left _ e),fun e => h (Finset.mem_union_right _ e)⟩

private theorem joinFresh {S : Finset Nat} {l r : List Nat}
    (h : FreshList S l) (k : FreshList (S ∪ l.toFinset) r) : FreshList S (l ++ r) := by
  simp only [FreshList,List.nodup_append,List.mem_append,
    Finset.mem_union,List.mem_toFinset] at *
  grind

private theorem addFresh {S : Finset Nat} {l : List Nat}
    (h : a ∉ S) (k : FreshList (insert a S) l) : FreshList S (a :: l) := by
  simp only [FreshList,List.nodup_cons,List.mem_cons,Finset.mem_insert] at *
  grind

private theorem atomEq {n : Nat} {r : L.Relations n} {ts : Fin n → Term L}
    (h : (Formula.atom r ts : Pure L).Alpha B) : B = .atom r ts := by
  cases B <;> simp only [Alpha,alphaCode,reduceCtorEq] at h
  injection h with e he ht
  subst e
  cases he
  have hh := eq_of_heq ht
  congr 1
  funext i
  have inv : (fun n : Nat => n / 2) ∘ leafCode [] = id := by
    funext n
    simp [leafCode]
  have hi := congrArg (fun t : Term L => t.relabel (fun n => n / 2)) (congrFun hh i)
  simpa [Language.Term.relabel_relabel,inv] using hi.symm

variable [DecidableEq (Pure L)] {Γ Δ Ξ Λ : Context L}

theorem Covers.add (h : Covers σ Γ Ξ) (k : (A.subst σ).Alpha B) :
    Covers σ (insert A Γ) (insert B Ξ) := by
  intro C m
  rcases Finset.mem_insert.mp m with rfl | m
  · exact ⟨_,Finset.mem_insert_self ..,k⟩
  obtain ⟨D,d,e⟩ := h m
  exact ⟨D,Finset.mem_insert_of_mem d,e⟩

omit [DecidableEq (Pure L)] in
theorem Covers.change (h : Covers σ Γ Ξ) (ha : a ∉ params Γ) (b : Nat) :
    Covers (update σ a (V b)) Γ Ξ := by
  intro C m
  obtain ⟨D,d,e⟩ := h m
  exact ⟨D,d,changeVar e (fun f => ha (Finset.mem_biUnion.mpr ⟨C,m,f⟩)) b⟩

omit [DecidableEq (Pure L)] in
theorem Covers.restrict (h : Covers σ Γ Ξ) (k : Δ ⊆ Γ) : Covers σ Δ Ξ :=
  fun _ m => h (k m)

omit [DecidableEq (Pure L)] in
private theorem moveLeaf (h : closes Γ Δ) (l : Covers σ Γ Ξ) (r : Covers σ Δ Λ) :
    closes Ξ Λ := by
  rcases h with h | ⟨A,m,e,n⟩
  · obtain ⟨B,b,k⟩ := l h
    left
    cases B <;> simp_all [Alpha,alphaCode,subst]
  obtain ⟨B,b,k⟩ := l m
  obtain ⟨D,d,j⟩ := r n
  cases A <;> simp only [atomic,reduceCtorEq] at e
  simp only [subst] at k j
  rw [atomEq k] at b
  rw [atomEq j] at d
  exact .inr ⟨_,b,rfl,d⟩

omit [DecidableEq (Pure L)] in
private theorem invconj (h : ((Formula.conj A B).subst σ).Alpha D) :
    ∃ u v, D = Formula.conj u v ∧
      (A.subst σ).Alpha u ∧ (B.subst σ).Alpha v := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.conj.injEq] at h
  exact ⟨_,_,rfl,h⟩

omit [DecidableEq (Pure L)] in
private theorem invdisj (h : ((Formula.disj A B).subst σ).Alpha D) :
    ∃ u v, D = Formula.disj u v ∧
      (A.subst σ).Alpha u ∧ (B.subst σ).Alpha v := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.disj.injEq] at h
  exact ⟨_,_,rfl,h⟩

omit [DecidableEq (Pure L)] in
private theorem invimp (h : ((Formula.imp A B).subst σ).Alpha D) :
    ∃ u v, D = Formula.imp u v ∧
      (A.subst σ).Alpha u ∧ (B.subst σ).Alpha v := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.imp.injEq] at h
  exact ⟨_,_,rfl,h⟩

omit [DecidableEq (Pure L)] in
private theorem invall (h : ((Formula.all x B).subst σ).Alpha D) :
    ∃ u v, D = Formula.all u v ∧
      (∀ t : Term L, ((B.inst x t).subst σ).Alpha (v.inst u (t.subst σ))) := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.all.injEq,true_and] at h
  exact ⟨_,_,rfl,quantify h⟩

omit [DecidableEq (Pure L)] in
private theorem invex (h : ((Formula.ex x B).subst σ).Alpha D) :
    ∃ u v, D = Formula.ex u v ∧
      (∀ t : Term L, ((B.inst x t).subst σ).Alpha (v.inst u (t.subst σ))) := by
  cases D <;> simp only [Alpha,subst,alphaCode,reduceCtorEq,Formula.ex.injEq,true_and] at h
  exact ⟨_,_,rfl,quantify h⟩

variable {c : Bool}

private theorem collapseK {S : Finset Nat} {n : Nat}
    (h : ∃ q : LK c (Ξ ∪ Ξ) (Λ ∪ Λ), q.height = n ∧ FreshList S (eigenK q)) :
    ∃ q : LK c Ξ Λ, q.height = n ∧ FreshList S (eigenK q) := by
  rw [Finset.union_idempotent, Finset.union_idempotent] at h
  exact h

private theorem collapseJ {S : Finset Nat} {n : Nat}
    (h : ∃ q : LJ c (Ξ ∪ Ξ) D, q.height = n ∧ FreshList S (eigenJ q)) :
    ∃ q : LJ c Ξ D, q.height = n ∧ FreshList S (eigenJ q) := by
  rw [Finset.union_idempotent] at h
  exact h

theorem transportK {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Δ Ξ Λ : Context L}
    (p : LK c Γ Δ) (σ : Nat → Term L) (S : Finset Nat) :
    Covers σ Γ Ξ → Covers σ Δ Λ → ∃ q : LK c Ξ Λ,
      q.height = p.height ∧ FreshList S (eigenK q) := by
  induction p generalizing Ξ Λ σ S with
  | leaf h =>
    intro l r
    exact ⟨.leaf (moveLeaf h l r),rfl,by simp [FreshList,eigenK]⟩
  | conjL h p ip =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,uH,vH⟩ := invconj e
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add vH |>.add uH) r
    exact ⟨.conjL m p1, by simp only [LK.height,ph],
      pf⟩
  | conjR h p q ip iq =>
    intro l r
    obtain ⟨P,m,e⟩ := r h
    obtain ⟨u,v,rfl,uH,vH⟩ := invconj e
    obtain ⟨p1,ph,pf⟩ := ip σ S l (r.add uH)
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenK p1).toFinset) l (r.add vH)
    exact ⟨.conjR m p1 q1, by simp only [LK.height,ph,qh],
      joinFresh pf qf⟩
  | disjL h p q ip iq =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,uH,vH⟩ := invdisj e
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add uH) r
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenK p1).toFinset) (l.add vH) r
    exact ⟨.disjL m p1 q1, by simp only [LK.height,ph,qh],
      joinFresh pf qf⟩
  | disjR h p ip =>
    intro l r
    obtain ⟨P,m,e⟩ := r h
    obtain ⟨u,v,rfl,uH,vH⟩ := invdisj e
    obtain ⟨p1,ph,pf⟩ := ip σ S l ((r.add vH).add uH)
    exact ⟨.disjR m p1, by simp only [LK.height,ph],
      pf⟩
  | impL h p q ip iq =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,uH,vH⟩ := invimp e
    obtain ⟨p1,ph,pf⟩ := ip σ S l (r.add uH)
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenK p1).toFinset) (l.add vH) r
    exact ⟨.impL m p1 q1, by simp only [LK.height,ph,qh],
      joinFresh pf qf⟩
  | impR h p ip =>
    intro l r
    obtain ⟨P,m,e⟩ := r h
    obtain ⟨u,v,rfl,uH,vH⟩ := invimp e
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add uH) (r.add vH)
    exact ⟨.impR m p1, by simp only [LK.height,ph],
      pf⟩
  | allL h t p ip =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,z⟩ := invall e
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add (z t)) r
    exact ⟨.allL m (t.subst σ) p1, by simp only [LK.height,ph],
      pf⟩
  | exR h t p ip =>
    intro l r
    obtain ⟨P,m,e⟩ := r h
    obtain ⟨u,v,rfl,z⟩ := invex e
    obtain ⟨p1,ph,pf⟩ := ip σ S l (r.add (z t))
    exact ⟨.exR m (t.subst σ) p1, by simp only [LK.height,ph],
      pf⟩
  | exL h a ha p ip =>
    intro l r
    obtain ⟨b,bs,bf⟩ := chooseFresh S (params Ξ ∪ params Λ)
    have ll := l.change (a := a) (fun m => ha (Finset.mem_union_left _ m)) b
    have rr := r.change (a := a) (fun m => ha (Finset.mem_union_right _ m)) b
    obtain ⟨P,m,e⟩ := ll h
    obtain ⟨u,v,rfl,z⟩ := invex e
    specialize z (V a)
    simp only [Language.Term.subst,update_self] at z
    obtain ⟨p1,ph,pf⟩ := ip (update σ a (V b)) (insert b S) (ll.add z) rr
    exact ⟨.exL m b bf p1, by simp only [LK.height,ph],
      addFresh bs pf⟩
  | allR h a ha p ip =>
    intro l r
    obtain ⟨b,bs,bf⟩ := chooseFresh S (params Ξ ∪ params Λ)
    have ll := l.change (a := a) (fun m => ha (Finset.mem_union_left _ m)) b
    have rr := r.change (a := a) (fun m => ha (Finset.mem_union_right _ m)) b
    obtain ⟨P,m,e⟩ := rr h
    obtain ⟨u,v,rfl,z⟩ := invall e
    specialize z (V a)
    simp only [Language.Term.subst,update_self] at z
    obtain ⟨p1,ph,pf⟩ := ip (update σ a (V b)) (insert b S) ll (rr.add z)
    exact ⟨.allR m b bf p1, by simp only [LK.height,ph],
      addFresh bs pf⟩
  | cut ok F p q ip iq =>
    intro l r
    apply collapseK
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.restrict Finset.subset_union_left) ((r.restrict Finset.subset_union_left).add (B := F.subst σ) rfl)
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenK p1).toFinset) ((l.restrict Finset.subset_union_right).add (B := F.subst σ) rfl) (r.restrict Finset.subset_union_right)
    exact ⟨.cut ok (F.subst σ) p1 q1, by simp only [LK.height,ph,qh],
      joinFresh pf qf⟩

theorem transportJ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Ξ : Context L} {C D : Pure L}
    (p : LJ c Γ C) (σ : Nat → Term L) (S : Finset Nat) :
    Covers σ Γ Ξ → (C.subst σ).Alpha D → ∃ q : LJ c Ξ D,
      q.height = p.height ∧ FreshList S (eigenJ q) := by
  induction p generalizing Ξ D σ S with
  | @leaf _ C h =>
    intro l r
    have rr : Covers σ {C} {D} := by
      intro A m
      rw [Finset.mem_singleton.mp m]
      exact ⟨D,Finset.mem_singleton_self _,r⟩
    exact ⟨.leaf (moveLeaf h l rr),rfl,by simp [FreshList,eigenJ]⟩
  | conjL h p ip =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,uH,vH⟩ := invconj e
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add vH |>.add uH) r
    exact ⟨.conjL m p1, by simp only [LJ.height,ph],
      pf⟩
  | conjR p q ip iq =>
    intro l r
    obtain ⟨u,v,rfl,uH,vH⟩ := invconj r
    obtain ⟨p1,ph,pf⟩ := ip σ S l uH
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenJ p1).toFinset) l vH
    exact ⟨.conjR p1 q1, by simp only [LJ.height,ph,qh],
      joinFresh pf qf⟩
  | disjL h p q ip iq =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,uH,vH⟩ := invdisj e
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add uH) r
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenJ p1).toFinset) (l.add vH) r
    exact ⟨.disjL m p1 q1, by simp only [LJ.height,ph,qh],
      joinFresh pf qf⟩
  | impL h p q ip iq =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,uH,vH⟩ := invimp e
    obtain ⟨p1,ph,pf⟩ := ip σ S l uH
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenJ p1).toFinset) (l.add vH) r
    exact ⟨.impL m p1 q1, by simp only [LJ.height,ph,qh],
      joinFresh pf qf⟩
  | impR p ip =>
    intro l r
    obtain ⟨u,v,rfl,uH,vH⟩ := invimp r
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add uH) vH
    exact ⟨.impR p1, by simp only [LJ.height,ph],
      pf⟩
  | allL h t p ip =>
    intro l r
    obtain ⟨P,m,e⟩ := l h
    obtain ⟨u,v,rfl,z⟩ := invall e
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.add (z t)) r
    exact ⟨.allL m (t.subst σ) p1, by simp only [LJ.height,ph],
      pf⟩
  | exR t p ip =>
    intro l r
    obtain ⟨u,v,rfl,z⟩ := invex r
    obtain ⟨p1,ph,pf⟩ := ip σ S l (z t)
    exact ⟨.exR (t.subst σ) p1, by simp only [LJ.height,ph],
      pf⟩
  | exL h a ha p ip =>
    intro l r
    obtain ⟨b,bs,bf⟩ := chooseFresh S (params Ξ ∪ D.fv)
    have ll := l.change (a := a) (fun m => ha (Finset.mem_union_left _ m)) b
    have rr := changeVar r (a := a) (fun m => ha (Finset.mem_union_right _ m)) b
    obtain ⟨P,m,e⟩ := ll h
    obtain ⟨u,v,rfl,z⟩ := invex e
    specialize z (V a)
    simp only [Language.Term.subst,update_self] at z
    obtain ⟨p1,ph,pf⟩ := ip (update σ a (V b)) (insert b S) (ll.add z) rr
    exact ⟨.exL m b bf p1, by simp only [LJ.height,ph],
      addFresh bs pf⟩
  | allR a ha p ip =>
    intro l r
    obtain ⟨b,bs,bf⟩ := chooseFresh S (params Ξ ∪ D.fv)
    have ll := l.change (a := a) (fun m => ha (Finset.mem_union_left _ m)) b
    have rr := changeVar r (a := a) (fun m => ha (Finset.mem_union_right _ m)) b
    obtain ⟨u,v,rfl,z⟩ := invall rr
    specialize z (V a)
    simp only [Language.Term.subst,update_self] at z
    obtain ⟨p1,ph,pf⟩ := ip (update σ a (V b)) (insert b S) ll z
    exact ⟨.allR b bf p1, by simp only [LJ.height,ph],
      addFresh bs pf⟩
  | cut ok F p q ip iq =>
    intro l r
    apply collapseJ
    obtain ⟨p1,ph,pf⟩ := ip σ S (l.restrict Finset.subset_union_left) (show (F.subst σ).Alpha (F.subst σ) from rfl)
    obtain ⟨q1,qh,qf⟩ := iq σ (S ∪ (eigenJ p1).toFinset) ((l.restrict Finset.subset_union_right).add (B := F.subst σ) rfl) r
    exact ⟨.cut ok (F.subst σ) p1 q1, by simp only [LJ.height,ph,qh],
      joinFresh pf qf⟩
  | disjR₁ p ip =>
    intro l r
    obtain ⟨u,v,rfl,uH,vH⟩ := invdisj r
    obtain ⟨p1,ph,pf⟩ := ip σ S l uH
    exact ⟨.disjR₁ p1, by simp only [LJ.height,ph],
      pf⟩
  | disjR₂ p ip =>
    intro l r
    obtain ⟨u,v,rfl,uH,vH⟩ := invdisj r
    obtain ⟨p1,ph,pf⟩ := ip σ S l vH
    exact ⟨.disjR₂ p1, by simp only [LJ.height,ph],
      pf⟩

omit [DecidableEq (Pure L)] in
theorem coversId (h : Γ ⊆ Ξ) : Covers V Γ Ξ := by
  intro A m
  exact ⟨A,h m,by rw [SubProof.identity]; rfl⟩

theorem coversImage (σ : Nat → Term L) (Γ : Context L) :
    Covers σ Γ (Γ.image (fun A => A.subst σ)) :=
  fun _ m => ⟨_,Finset.mem_image_of_mem _ m,rfl⟩

theorem weakenK {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Δ Ξ Λ : Context L}
    (p : LK c Γ Δ) (S : Finset Nat) :
    Γ ⊆ Ξ → Δ ⊆ Λ → ∃ q : LK c Ξ Λ,
      q.height = p.height ∧ FreshList S (eigenK q) := by
  intro l r
  exact transportK p V S (coversId l) (coversId r)

theorem substituteK {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Δ : Context L}
    (p : LK c Γ Δ) (σ : Nat → Term L) (S : Finset Nat) :
    ∃ q : LK c (Γ.image (fun A => A.subst σ)) (Δ.image (fun A => A.subst σ)),
      q.height = p.height ∧ FreshList S (eigenK q) := by
  exact transportK p σ S (coversImage σ Γ) (coversImage σ Δ)

theorem weakenJ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ Ξ : Context L} {C : Pure L}
    (p : LJ c Γ C) (S : Finset Nat) :
    Γ ⊆ Ξ → ∃ q : LJ c Ξ C,
      q.height = p.height ∧ FreshList S (eigenJ q) := by
  intro l
  exact transportJ p V S (coversId l) (by rw [SubProof.identity]; rfl)

theorem substituteJ {L : Language.{u,v}} [DecidableEq (Pure L)] {c : Bool}
    {Γ : Context L} {C : Pure L}
    (p : LJ c Γ C) (σ : Nat → Term L) (S : Finset Nat) :
    ∃ q : LJ c (Γ.image (fun A => A.subst σ)) (C.subst σ),
      q.height = p.height ∧ FreshList S (eigenJ q) := by
  exact transportJ p σ S (coversImage σ Γ) rfl

theorem identityK {Γ Δ : Context L} {A : Pure L} :
    A ∈ Γ → A ∈ Δ → Nonempty (LKFree Γ Δ) := by
  induction A using (measure (fun a : Pure L => a.rank)).wf.induction generalizing Γ Δ with
  | h A ih =>
    change ∀ B : Pure L, B.rank < A.rank → _ at ih
    intro l r
    cases A with
    | equal h => contradiction
    | bot => exact ⟨.leaf (.inl l)⟩
    | atom => exact ⟨.leaf (.inr ⟨_,l,rfl,r⟩)⟩
    | conj A B =>
      obtain ⟨p⟩ := ih A (by simp [Formula.rank]; omega) (Γ := insert A (insert B Γ))
        (Δ := insert A Δ) (by simp) (by simp)
      obtain ⟨q⟩ := ih B (by simp [Formula.rank]; omega) (Γ := insert A (insert B Γ))
        (Δ := insert B Δ) (by simp) (by simp)
      exact ⟨.conjL l (.conjR r p q)⟩
    | disj A B =>
      obtain ⟨p⟩ := ih A (by simp [Formula.rank]; omega) (Γ := insert A Γ)
        (Δ := insert A (insert B Δ)) (by simp) (by simp)
      obtain ⟨q⟩ := ih B (by simp [Formula.rank]; omega) (Γ := insert B Γ)
        (Δ := insert A (insert B Δ)) (by simp) (by simp)
      exact ⟨.disjL l (.disjR r p) (.disjR r q)⟩
    | imp A B =>
      obtain ⟨p⟩ := ih A (by simp [Formula.rank]; omega) (Γ := insert A Γ)
        (Δ := insert A (insert B Δ)) (by simp) (by simp)
      obtain ⟨q⟩ := ih B (by simp [Formula.rank]; omega) (Γ := insert B (insert A Γ))
        (Δ := insert B Δ) (by simp) (by simp)
      exact ⟨.impR r (.impL (Finset.mem_insert_of_mem l) p q)⟩
    | all x A | ex x A =>
      obtain ⟨a,_,ha⟩ := chooseFresh ∅ (params Γ ∪ params Δ)
      let B := A.inst x (V a)
      obtain ⟨p⟩ := ih B (by simp [B,inst,SubProof.rank,Formula.rank])
        (Γ := insert B Γ) (Δ := insert B Δ) (by simp) (by simp)
      first
      | exact ⟨.allR r a ha (.allL l (V a) p)⟩
      | exact ⟨.exL l a ha (.exR r (V a) p)⟩

theorem identityJ {Γ : Context L} {A : Pure L} :
    A ∈ Γ → Nonempty (LJFree Γ A) := by
  induction A using (measure (fun a : Pure L => a.rank)).wf.induction generalizing Γ with
  | h A ih =>
    change ∀ B : Pure L, B.rank < A.rank → _ at ih
    intro l
    cases A with
    | equal h => contradiction
    | bot => exact ⟨.leaf (.inl l)⟩
    | atom => exact ⟨.leaf (.inr ⟨_,l,rfl,Finset.mem_singleton_self _⟩)⟩
    | conj A B =>
      obtain ⟨p⟩ := ih A (by simp [Formula.rank]; omega) (Γ := insert A (insert B Γ)) (by simp)
      obtain ⟨q⟩ := ih B (by simp [Formula.rank]; omega) (Γ := insert A (insert B Γ)) (by simp)
      exact ⟨.conjL l (.conjR p q)⟩
    | disj A B =>
      obtain ⟨p⟩ := ih A (by simp [Formula.rank]; omega) (Γ := insert A Γ) (by simp)
      obtain ⟨q⟩ := ih B (by simp [Formula.rank]; omega) (Γ := insert B Γ) (by simp)
      exact ⟨.disjL l (.disjR₁ p) (.disjR₂ q)⟩
    | imp A B =>
      obtain ⟨p⟩ := ih A (by simp [Formula.rank]; omega) (Γ := insert A Γ) (by simp)
      obtain ⟨q⟩ := ih B (by simp [Formula.rank]; omega) (Γ := insert B (insert A Γ)) (by simp)
      exact ⟨.impR (.impL (Finset.mem_insert_of_mem l) p q)⟩
    | all x A | ex x A =>
      obtain ⟨a,_,ha⟩ := chooseFresh ∅ (params Γ ∪ (A.fv.erase x))
      let B := A.inst x (V a)
      obtain ⟨p⟩ := ih B (by simp [B,inst,SubProof.rank,Formula.rank])
        (Γ := insert B Γ) (by simp)
      first
      | exact ⟨.allR a ha (.allL l (V a) p)⟩
      | exact ⟨.exL l a ha (.exR (V a) p)⟩

end PC2D1.FND04.Structural
