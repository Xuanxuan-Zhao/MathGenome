import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TwoChoice
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion

namespace PC2D1.FND04.TwoChoice
open FirstOrder FOL Deductions
universe u v
variable {L : Language.{u,v}} {r : L.Relations 2} {Γ : Context L true}
  {A B C P : F L} {x y z n i : Nat}
local notation "V" => Language.Term.var

private def D (Γ : Context L true) (A : F L) :=
  Distinct Γ → ∃ p, Checks false Γ p A

private theorem hyp (h : (i,A) ∈ Γ) : D Γ A := fun _ => ⟨_, .hyp h⟩
private theorem top : D ((i,A)::Γ) A := hyp (.head _)
private theorem D.w (h : D Γ A) : D ((i,B)::Γ) A := by
  intro hd
  obtain ⟨p,hp⟩ := h (List.nodup_cons.mp hd).2
  obtain ⟨_,_,_,ht⟩ := Insertion.weakening (k := false) (Γ := Γ) (p := p) (A := A)
    ⟨(List.nodup_cons.mp hd).2,hp⟩ hd (fun _ hj => .tail _ hj) 0
  exact ⟨_,ht⟩

private theorem D.mp (h : D Γ (.imp A B)) (g : D Γ A) : D Γ B := by
  intro d
  obtain ⟨_,p⟩ := h d
  obtain ⟨_,q⟩ := g d
  exact ⟨_,.app p q⟩
private theorem D.both (h : D Γ A) (g : D Γ B) : D Γ (.conj A B) := by
  intro d
  obtain ⟨_,p⟩ := h d
  obtain ⟨_,q⟩ := g d
  exact ⟨_,.pair p q⟩
private theorem D.left (h : D Γ (.conj A B)) : D Γ A := by
  intro d
  obtain ⟨_,p⟩ := h d
  exact ⟨_,.fst p⟩
private theorem D.right (h : D Γ (.conj A B)) : D Γ B := by
  intro d
  obtain ⟨_,p⟩ := h d
  exact ⟨_,.snd p⟩
private theorem D.inl (h : D Γ A) : D Γ (.disj A B) := by
  intro d
  obtain ⟨_,p⟩ := h d
  exact ⟨_,.inl p⟩
private theorem D.inr (h : D Γ B) : D Γ (.disj A B) := by
  intro d
  obtain ⟨_,p⟩ := h d
  exact ⟨_,.inr p⟩

private theorem avail (Γ : Context L true) : ∃ i, Available i Γ := by
  let s := (Γ.map Prod.fst).toFinset
  exact ⟨s.sup id + 1, fun h => Nat.not_succ_le_self _ (Finset.le_sup
    (f := id) (show s.sup id + 1 ∈ s from List.mem_toFinset.mpr h))⟩

private theorem lam (h : ∀ i, D ((i,A)::Γ) B) : D Γ (.imp A B) := by
  intro d
  obtain ⟨j,hj⟩ := avail Γ
  obtain ⟨_,p⟩ := h j (List.nodup_cons.mpr ⟨hj,d⟩)
  exact ⟨_,.lam hj p⟩

private theorem D.cases (h : D Γ (.disj A B)) (l : ∀ i, D ((i,A)::Γ) C)
    (m : ∀ i, D ((i,B)::Γ) C) : D Γ C := by
  intro d
  obtain ⟨j,hj⟩ := avail Γ
  obtain ⟨_,p⟩ := h d
  obtain ⟨_,q⟩ := l j (List.nodup_cons.mpr ⟨hj,d⟩)
  obtain ⟨_,t⟩ := m j (List.nodup_cons.mpr ⟨hj,d⟩)
  exact ⟨_,.split p hj q hj t⟩

private theorem selfInst (A : F L) (x : Nat) : A.inst x (V x) = A := by
  simp [Formula.inst, single, SubProof.identity]

private theorem D.atSelf (h : D Γ (.all x A)) : D Γ A := by
  intro d
  obtain ⟨_,p⟩ := h d
  exact ⟨_,selfInst A x ▸ Checks.spec (V x) p⟩
private theorem D.atVar (y : Nat) (h : D Γ (.all x A)) : D Γ (A.inst x (V y)) := by
  intro d
  obtain ⟨_,p⟩ := h d
  exact ⟨_,.spec _ p⟩
private theorem D.pack (x : Nat) (h : D Γ A) : D Γ (.ex x A) := by
  intro d
  obtain ⟨p,hp⟩ := h d
  have q : Checks false Γ p (A.inst x (V x)) := by rwa [selfInst]
  exact ⟨_,.pack q⟩
private theorem gen (fr : Fresh x Γ) (h : D Γ A) : D Γ (.all x A) := by
  intro d
  obtain ⟨p,hp⟩ := h d
  have q : Checks false Γ p (A.inst x (V x)) := by rwa [selfInst]
  exact ⟨_,.gen fr (by simp [Formula.fv]) q⟩
private theorem D.unpack (h : D Γ (.ex x A)) (fr : Fresh x Γ) (fc : x ∉ C.fv)
    (g : ∀ i, D ((i,A)::Γ) C) : D Γ C := by
  intro d
  obtain ⟨j,hj⟩ := avail Γ
  obtain ⟨_,p⟩ := h d
  obtain ⟨q,hq⟩ := g j (List.nodup_cons.mpr ⟨hj,d⟩)
  have t : Checks false ((j,A.inst x (V x))::Γ) q C := by rwa [selfInst]
  exact ⟨_,.unpack p fr (by simp [Formula.fv]) fc hj t⟩

private theorem refl (x : Nat) : D Γ (eq x x) := fun _ => ⟨_,.refl rfl _⟩
private theorem D.transport (B : F L) (i : Nat) (h : D Γ (eq x y))
    (g : D Γ (B.inst i (V x))) : D Γ (B.inst i (V y)) := by
  intro d
  obtain ⟨_,p⟩ := h d
  obtain ⟨_,q⟩ := g d
  exact ⟨_,.replace rfl p q⟩

private theorem substMem (σ : Nat → Term L) (a b : Nat) (ha : σ x = V a) (hb : σ y = V b) :
    (mem r x y).subst σ = mem r a b := by
  unfold mem
  rw [Formula.subst]
  congr 1
  funext j
  split <;> simp [ha,hb]

private def rename (i j k : Nat) := if k = i then j else k
private theorem im (i j x y : Nat) :
    (mem r x y).inst i (V j) = mem r (rename i j x) (rename i j y) := by
  apply substMem <;> simp [single, Function.update_apply,rename,apply_ite] <;> grind
private theorem ie (i j x y : Nat) :
    (eq x y : F L).inst i (V j) = eq (rename i j x) (rename i j y) := by
  simp [eq, Formula.inst, Formula.subst, single, Function.update_apply,rename,apply_ite]
  grind
private theorem D.sym (h : D Γ (eq x y)) : D Γ (eq y x) := by
  have t := h.transport (eq (x+1) x) (x+1) (by simpa [ie,rename] using (refl (Γ := Γ) x))
  simpa [ie,rename] using t
private theorem D.trans (h : D Γ (eq x y)) (g : D Γ (eq y z)) : D Γ (eq x z) := by
  have t := g.transport (eq x (x+1)) (x+1) (by simpa [ie,rename] using h)
  simpa [ie,rename] using t
private theorem D.move (h : D Γ (eq x y)) (g : D Γ (mem r z x)) : D Γ (mem r z y) := by
  have t := h.transport (mem r z (z+1)) (z+1) (by simpa [im,rename] using g)
  simpa [im,rename] using t

private theorem binder (A : F L) (i j k : Nat) (h : k ≠ j) :
    A.binderName k (single i (V j)) = k := by
  unfold Formula.binderName
  apply ite_eq_right
  simp only [Finset.mem_biUnion,Finset.mem_erase]
  rintro ⟨y,⟨hn,_⟩,hy⟩
  by_cases e : y = i
  · simp [single,e,h] at hy
  · simp [single,e,Ne.symm hn] at hy

private theorem ia (A : F L) (i j k : Nat) (h : k ≠ j) (g : k ≠ i) :
    (A.all k).inst i (V j) = .all k (A.inst i (V j)) := by
  simp only [Formula.inst,Formula.subst,binder A i j k h]
  have e : single i (V j : Term L) k = V k := Function.update_of_ne g _ _
  rw [← e, Function.update_eq_self]
private theorem ix (A : F L) (i j k : Nat) (h : k ≠ j) (g : k ≠ i) :
    (A.ex k).inst i (V j) = .ex k (A.inst i (V j)) := by
  simp only [Formula.inst,Formula.subst,binder A i j k h]
  have e : single i (V j : Term L) k = V k := Function.update_of_ne g _ _
  rw [← e, Function.update_eq_self]

private theorem ic (A B : F L) (i j : Nat) :
    (A.conj B).inst i (V j) = .conj (A.inst i (V j)) (B.inst i (V j)) := by
  simp [Formula.inst, Formula.subst]
private theorem io (A B : F L) (i j : Nat) :
    (A.disj B).inst i (V j) = .disj (A.inst i (V j)) (B.inst i (V j)) := by
  simp [Formula.inst, Formula.subst]
private theorem ii (A B : F L) (i j : Nat) :
    (A.imp B).inst i (V j) = .imp (A.inst i (V j)) (B.inst i (V j)) := by
  simp [Formula.inst, Formula.subst]

private theorem fm (x y : Nat) : (mem r x y).fv = {x,y} := by
  ext k
  simp [mem,Formula.fv]

private theorem fe (x y : Nat) : (eq x y : F L).fv = {x,y} := by
  simp [eq, Formula.fv]

private theorem D.restore (h : D Γ (P.inst i (V x))) (hi : i ∉ P.fv) : D Γ P := by
  intro d
  obtain ⟨_,p⟩ := h d
  have e := SubProof.congruence P P (single i (V x)) V rfl
    (fun y hy => Function.update_of_ne (show y ≠ i from by rintro rfl; contradiction) _ _)
  rw [SubProof.identity] at e
  exact ⟨_,.alpha p e⟩

private theorem freshCons :
    Fresh x ((i,A)::Γ) ↔ x ∉ A.fv ∧ Fresh x Γ := by
  simp [Fresh]

private theorem distinct01
    (hz : D Γ (sep r (n+7) n (n+9) .bot))
    (ho : D Γ (pair r (n+7) (n+1) n n)) :
    D Γ (Formula.neg (eq n (n+1))) := by
  have one := ho.atVar n
  have zero := hz.atVar n
  simp [iffF,ic,ii,im,io,ie,rename] at one zero
  have hz' := one.right.mp (refl n).inl
  apply lam
  intro j
  exact (zero.left.w.mp (top.sym.move hz'.w)).right

private theorem inhab {s t : Nat} (hi : Fresh i Γ)
    (hs : D Γ (sep r i s t ((eq i x).disj P)))
    (hx : D Γ (mem r x t)) (a : s ≠ i) (b : t ≠ i) (c : x ≠ i) :
    D Γ (eligible r i t s) := by
  have e := hs.atVar x
  simp [iffF,ic,ii,im,io,ie,rename,a,b,c] at e
  have hx' := e.right.mp (hx.both (refl x).inl)
  apply D.both
  · intro d
    obtain ⟨p,hp⟩ := hx' d
    have g : Checks false Γ p ((mem r i s).inst i (V x)) := by simpa [im,rename,a] using hp
    exact ⟨_,.pack g⟩
  · apply gen hi
    apply lam
    intro j
    exact (hs.atSelf.left.w.mp top).left

private theorem collapse {s t u : Nat} (hi : Fresh i Γ) (hp : i ∉ P.fv)
    (hs : D Γ (sep r i s t ((eq i x).disj P)))
    (hu : D Γ (sep r i u t ((eq i y).disj P)))
    (he : D Γ (.imp (.all i (iffF (mem r i s) (mem r i u))) (eq s u))) :
    D Γ (P.imp (eq s u)) := by
  apply lam
  intro j
  apply he.w.mp
  apply gen (freshCons.mpr ⟨hp,hi⟩)
  apply D.both
  · apply lam
    intro k
    exact hu.atSelf.right.w.w.mp ((hs.atSelf.left.w.w.mp top).left.both top.w.inr)
  · apply lam
    intro k
    exact hs.atSelf.right.w.w.mp ((hu.atSelf.left.w.w.mp top).left.both top.w.inr)

set_option maxHeartbeats 2000000

private theorem restrictGraph
    (hf : Fresh (n+8) Γ) (ha : Fresh (n+5) Γ) (hb : Fresh (n+6) Γ)
    (h : D Γ (fullChoice r n))
    (hu : D Γ (eligible r (n+7) (n+2) (n+3)))
    (hv : D Γ (eligible r (n+7) (n+2) (n+4))) :
    D Γ (choices r n) := by
  apply h.unpack hf (by simp [choices,Formula.fv,fm,fe])
  intro j
  -- Give the two conjuncts names before specializing.
  let total : F L := .all (n+3) ((eligible r (n+7) (n+2) (n+3)).imp
    (.ex (n+5) (value r n (n+3) (n+5))))
  let unique : F L := .all (n+3) (.all (n+4) (.all (n+5) (.all (n+6)
    ((value r n (n+3) (n+5)).imp ((value r n (n+4) (n+6)).imp
      ((eq (n+3) (n+4)).imp (eq (n+5) (n+6))))))))
  have g := top (i := j) (Γ := Γ) (A := total.conj unique)
  have eu := g.left.atSelf.mp hu.w
  have tv := g.left.atVar (n+4)
  have ev : D ((j,total.conj unique)::Γ) (.ex (n+6) (value r n (n+4) (n+6))) := by
    have t : D ((j,total.conj unique)::Γ) (.ex (n+5) (value r n (n+4) (n+5))) := by
      apply D.mp _ hv.w
      simpa [eligible,value,entry,pair,iffF,ia,ix,ii,ic,io,ie,im,rename] using tv
    -- Change the bound output name by alpha conversion.
    intro d
    obtain ⟨_,p⟩ := t d
    have e := (SubProof.rename (value r n (n+4) (n+5)) (n+5) (n+6)
      (by simp [value,entry,pair,iffF,Formula.fv,fm,fe])).2
    refine ⟨_,.alpha p ?_⟩
    simpa [value,entry,pair,iffF,ia,ix,ii,ic,io,ie,im,rename] using e
  have un := g.right.atSelf.atSelf.atSelf.atSelf
  apply eu.unpack (freshCons.mpr ⟨by
    simp [total,unique,value,entry,pair,eligible,iffF,Formula.fv,fm,fe],ha⟩)
    (by simp [choices,Formula.fv,fm,fe])
  intro k
  have a := top (Γ := (j,total.conj unique)::Γ) (i := k) (A := value r n (n+3) (n+5))
  apply (ev.w (i := k) (B := value r n (n+3) (n+5))).unpack
    (freshCons.mpr ⟨by simp [value,entry,pair,iffF,Formula.fv,fm,fe],
      freshCons.mpr ⟨by simp [total,unique,value,entry,pair,eligible,iffF,Formula.fv,fm,fe],hb⟩⟩)
    (by simp [choices,Formula.fv,fm,fe])
  intro l
  apply D.pack
  apply D.pack
  exact a.left.w.both (top.left.both ((un.w.w.mp a.w).mp top))

/-- Split on the defining disjunctions. Unless P has already been
obtained the outputs are respectively zero and one. -/
private theorem compareValues {a b : Nat}
    (ha : D Γ ((eq a x).disj P)) (hb : D Γ ((eq b y).disj P))
    (hne : D Γ (Formula.neg (eq x y))) (he : D Γ (P.imp (eq a b))) :
    D Γ (P.disj P.neg) := by
  apply ha.cases _ (fun _ => top.inl)
  intro j
  apply (hb.w (i := j) (B := eq a x)).cases _ (fun _ => top.inl)
  intro k
  apply D.inr
  apply lam
  intro l
  exact hne.w.w.w.mp (top.w.w.sym.trans ((he.w.w.w.mp top).trans top.w))

private theorem finishChoice
    (hp : ∀ x ∈ P.fv, x < n)
    (ha : Fresh (n+5) Γ) (hb : Fresh (n+6) Γ)
    (h : D Γ (choices r n))
    (hu : D Γ (sep r (n+7) (n+3) (n+2) ((eq (n+7) n).disj P)))
    (hv : D Γ (sep r (n+7) (n+4) (n+2) ((eq (n+7) (n+1)).disj P)))
    (hne : D Γ (Formula.neg (eq n (n+1))))
    (he : D Γ (P.imp (eq (n+3) (n+4)))) :
    D Γ (P.disj P.neg) := by
  have fr : ∀ k, n+k ∉ P.fv := fun k h => Nat.not_lt_of_le (Nat.le_add_right _ _) (hp _ h)
  apply h.unpack ha (by simp [Formula.neg,Formula.fv,fr])
  intro j
  let body := (mem r (n+5) (n+3)).conj
    ((mem r (n+6) (n+4)).conj ((eq (n+3) (n+4) : F L).imp (eq (n+5) (n+6))))
  apply (top (Γ := Γ) (i := j) (A := body.ex (n+6))).unpack
    (freshCons.mpr ⟨by simp [Formula.fv],hb⟩) (by simp [Formula.neg,Formula.fv,fr])
  intro k
  have g := top (Γ := (j,body.ex (n+6))::Γ) (i := k) (A := body)
  have u := hu.atVar (n+5)
  have v := hv.atVar (n+6)
  simp [iffF,ii,ic,io,ie,im,rename] at u v
  apply compareValues _ _ hne.w.w
  · apply lam
    intro l
    exact g.right.right.w.mp (he.w.w.w.mp top)
  · exact (u.left.w.w.mp g.left).right.cases (fun _ => top.inl)
      (fun _ => (top.restore (fr 7)).inr)
  · exact (v.left.w.w.mp g.right.left).right.cases (fun _ => top.inl)
      (fun _ => (top.restore (fr 7)).inr)

private theorem useSets (hp : ∀ x ∈ P.fv, x < n)
    (fr : ∀ k, 5 ≤ k → k ≤ 8 → Fresh (n+k) Γ)
    (hz : D Γ (sep r (n+7) n (n+9) .bot))
    (ho : D Γ (pair r (n+7) (n+1) n n))
    (ht : D Γ (pair r (n+7) (n+2) n (n+1)))
    (hu : D Γ (sep r (n+7) (n+3) (n+2) ((eq (n+7) n).disj P)))
    (hv : D Γ (sep r (n+7) (n+4) (n+2) ((eq (n+7) (n+1)).disj P)))
    (he : D Γ (.imp (.all (n+7) (iffF (mem r (n+7) (n+3)) (mem r (n+7) (n+4))))
      (eq (n+3) (n+4))))
    (hc : D Γ (principle r n C)) (caseC : C ∈ [localChoice r n,fullChoice r n]) :
    D Γ (P.disj P.neg) := by
  have ne := distinct01 hz ho
  have f := fr 7 (by decide) (by decide)
  have same := collapse f (fun h => by have := hp _ h; omega) hu hv he
  have zero := ht.atVar n
  have one := ht.atVar (n+1)
  simp [iffF,ic,ii,io,im,ie,rename] at zero one
  have u := inhab f hu (zero.right.mp (refl n).inl) (by omega) (by omega) (by omega)
  have v := inhab f hv (one.right.mp (refl (n+1)).inr) (by omega) (by omega) (by omega)
  have choice := (hc.atSelf.atSelf.atSelf.mp ht).mp ne
  have a := fr 5 (by decide) (by decide)
  have b := fr 6 (by decide) (by decide)
  apply finishChoice hp a b _ hu hv ne same
  simp only [List.mem_cons,List.not_mem_nil,or_false] at caseC
  rcases caseC with rfl | rfl
  · exact (choice.atSelf.atSelf.mp u).mp v
  · exact restrictGraph (fr 8 (by decide) (by decide)) a b choice u v

private theorem axFresh (hp : ∀ x ∈ P.fv, x < n)
    (hc : C ∈ [localChoice r n,fullChoice r n]) {k : Nat} (hk : n ≤ k) :
    Fresh k (axioms r n P C) := by
  have h : k ∉ P.fv := fun e => Nat.not_lt_of_le hk (hp _ e)
  have cp : k ∉ (principle r n C).fv := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;>
      simp +contextual [principle,localChoice,fullChoice,choices,value,entry,pair,eligible,
        iffF,Formula.neg,Formula.fv,fe,fm]
  simp +contextual [axioms,sep,pair,iffF,Formula.fv,fe,fm,h,cp,Fresh]

theorem excludedMiddle : Expected.{u,v} := by
  intro L r P n hp C hc
  have root : Distinct (axioms r n P C) := by simp [Distinct,axioms]
  suffices D (axioms r n P C) (P.disj P.neg) by
    obtain ⟨p,hp'⟩ := this root
    exact ⟨⟨p,root,hp'⟩⟩
  have fr : ∀ k, Fresh (n+k) (axioms r n P C) :=
    fun k => axFresh hp hc (Nat.le_add_right _ _)
  have fp : ∀ k, n+k ∉ P.fv := fun k h => Nat.not_lt_of_le (Nat.le_add_right _ _) (hp _ h)
  have fn : n ∉ P.fv := fp 0
  have h0 : D (axioms r n P C) (.all (n+9) (.ex n (sep r (n+7) n (n+9) .bot))) :=
    hyp (i := 0) (.head _)
  have h1 : D (axioms r n P C) (.all n (.ex (n+1) (pair r (n+7) (n+1) n n))) :=
    hyp (i := 1) (.tail _ (.head _))
  have h2 : D (axioms r n P C) (.all n (.all (n+1) (.ex (n+2) (pair r (n+7) (n+2) n (n+1))))) :=
    hyp (i := 2) (.tail _ (.tail _ (.head _)))
  have h3 : D (axioms r n P C) (.all n (.all (n+2) (.ex (n+3) (sep r (n+7) (n+3) (n+2)
      ((eq (n+7) n).disj P))))) :=
    hyp (i := 3) (.tail _ (.tail _ (.tail _ (.head _))))
  have h4 : D (axioms r n P C) (.all (n+1) (.all (n+2) (.ex (n+4) (sep r (n+7) (n+4) (n+2)
      ((eq (n+7) (n+1)).disj P))))) :=
    hyp (i := 4) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h5 : D (axioms r n P C) (.all (n+3) (.all (n+4) ((.all (n+7)
      (iffF (mem r (n+7) (n+3)) (mem r (n+7) (n+4))) : F L).imp (eq (n+3) (n+4))))) :=
    hyp (i := 5) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have h6 : D (axioms r n P C) (principle r n C) :=
    hyp (i := 6) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  apply h0.atSelf.unpack (fr 0) (by simp [Formula.neg,Formula.fv,fn])
  intro a
  refine D.unpack h1.atSelf.w ?_ (by simp [Formula.neg,Formula.fv,fp]) ?_
  · simp [freshCons,fr,sep,iffF,Formula.fv,fm]
  intro b
  refine D.unpack h2.atSelf.atSelf.w.w ?_ (by simp [Formula.neg,Formula.fv,fp]) ?_
  · simp [freshCons,fr,sep,pair,iffF,Formula.fv,fm,fe]
  intro c
  refine D.unpack h3.atSelf.atSelf.w.w.w ?_ (by simp [Formula.neg,Formula.fv,fp]) ?_
  · simp [freshCons,fr,sep,pair,iffF,Formula.fv,fm,fe]
  intro d
  refine D.unpack h4.atSelf.atSelf.w.w.w.w ?_ (by simp [Formula.neg,Formula.fv,fp]) ?_
  · simp [freshCons,fr,sep,pair,iffF,Formula.fv,fm,fe,fp]
  intro e
  refine useSets hp ?_ top.w.w.w.w top.w.w.w top.w.w top.w top
    h5.atSelf.atSelf.w.w.w.w.w h6.w.w.w.w.w hc
  intro k lo hi
  simp [freshCons,fr,sep,pair,iffF,Formula.fv,fm,fe,fp]
  omega

end PC2D1.FND04.TwoChoice
