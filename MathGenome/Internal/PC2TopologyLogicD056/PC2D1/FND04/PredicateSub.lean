import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PredicateSub
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Insertion
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.PredicateSub
open Arithmetic HilbertSyntax InductionOrders Function FirstOrder
open FOL.SubProof
open private tfree tcomp tcong tid trel shift consCode from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
local notation "V" => Language.Term.var
local notation "T" => Tm [1]
local notation "H" => Fm [1]
local notation "F" => HA.Form [1]
local notation "S" => Nat → T
local notation "E" => fun i : Nat => (V (2*i) : T)

private def up (σ : S) (x : Nat) : S :=
  update (fun i => (σ i).relabel shift) x (V 1)

private abbrev Interpret := ∀ {n}, Letter [1] n → (Fin n → T) → F
private def plain : Interpret := fun r ts => .atom r ts

/- Evaluate into the upstream alpha code. The assignment already encodes
free and bound variables, so entering a binder shifts only odd indices. -/
private def den (I : Interpret) (σ : S) : H → F
  | .atom r ts => I r (fun i => (ts i).subst σ)
  | .equal s t => .equal rfl (s.subst σ) (t.subst σ)
  | .neg a => (den I σ a).neg
  | .imp a b => .imp (den I σ a) (den I σ b)
  | .all x a => .all 0 (den I (up σ x) a)

private theorem depD (I : Interpret) (a : H) {σ τ : S}
    (h : ∀ i ∈ a.fv, σ i = τ i) : den I σ a = den I τ a := by
  induction a generalizing σ τ with
  | atom r ts =>
    simp only [den]
    congr 1
    funext i
    exact tcong _ fun j hj => h j (by simp [Formula.fv,Formula.toFOL,FOL.Formula.fv]; exact ⟨i,hj⟩)
  | equal s t =>
    simp only [den]
    rw [tcong s (σ := σ) (τ := τ) fun i hi => h i (Finset.mem_union_left _ hi),
        tcong t (σ := σ) (τ := τ) fun i hi => h i (Finset.mem_union_right _ hi)]
  | neg a ih =>
    simp only [den]
    rw [ih (σ := σ) (τ := τ) fun i hi => h i (Finset.mem_union_left _ hi)]
  | imp a b ia ib =>
    simp only [den]
    rw [ia (σ := σ) (τ := τ) fun i hi => h i (Finset.mem_union_left _ hi),
        ib (σ := σ) (τ := τ) fun i hi => h i (Finset.mem_union_right _ hi)]
  | all x a ih =>
    simp only [den]
    congr 1
    apply ih
    intro i hi
    by_cases e : i = x
    · simp [up,e]
    simp [up,e,h i (Finset.mem_erase.mpr ⟨e,hi⟩)]

private theorem subD (I : Interpret) (a : H) (σ τ : S) :
    den I τ (a.subst σ) = den I (fun i => (σ i).subst τ) a := by
  induction a generalizing σ τ with
  | all x a ih =>
    simp only [Formula.subst,den,ih]
    congr 1
    apply depD
    intro i hi
    by_cases e : i = x
    · simp [e,up]
    rw [update_of_ne e,up,up,update_of_ne e,trel,tcomp]
    apply tcong
    intro j hj
    have ne : j ≠ a.toFOL.binderName x σ := fun he =>
      fresh _ _ _ i (Finset.mem_erase.mpr ⟨e,hi⟩) (he ▸ hj)
    simp [up,ne,trel]
  | _ => simp_all only [Formula.subst,den,tcomp]

private theorem instD (I : Interpret) (a : H) (σ : S) (x : Nat) (t : T) :
    den I σ (a.inst x t) = den I (update σ x (t.subst σ)) a := by
  rw [Formula.inst,subD]
  apply depD
  intro i _
  by_cases e : i = x <;> simp [FOL.single,e]

private def enc (Γ : List Nat) : S := fun i => V (FOL.Formula.leafCode Γ i)
private theorem codeD (a : H) (Γ : List Nat) :
    a.toFOL.alphaCode Γ = den plain (enc Γ) a := by
  induction a generalizing Γ with
  | all x a ih =>
    have he : enc (x::Γ) = up (enc Γ) x := by
      funext i
      by_cases e : i = x
      · simp [enc,up,e,FOL.Formula.leafCode]
      simp [enc,up,e,consCode Γ e]
    simp [Formula.toFOL,FOL.Formula.alphaCode,den,ih,he]
  | _ => simp_all only [Formula.toFOL,FOL.Formula.alphaCode,FOL.Formula.neg,den,plain,trel] <;> rfl

private def mapAtoms (I : Interpret) : F → F
  | .atom r ts => I r ts
  | .imp a b => .imp (mapAtoms I a) (mapAtoms I b)
  | .all x a => .all x (mapAtoms I a)
  | a => a

private theorem mapD (I : Interpret) (a : H) (σ : S) :
    mapAtoms I (den plain σ a) = den I σ a := by
  induction a generalizing σ <;> simp_all only [den,plain,mapAtoms,FOL.Formula.neg]

private theorem alphaD (a b : H) : a.Alpha b ↔ den plain E a = den plain E b := by
  unfold Formula.Alpha FOL.Formula.Alpha
  rw [codeD,codeD]
  rfl

private theorem alphaI (I : Interpret) {a b : H} (h : a.Alpha b) :
    den I E a = den I E b := by
  rw [← mapD,← mapD I b,(alphaD a b).mp h]

private theorem toSub (a : H) (σ : S) : (a.subst σ).toFOL = a.toFOL.subst σ := by
  induction a generalizing σ <;> simp_all [Formula.subst,Formula.toFOL,FOL.Formula.neg,FOL.Formula.subst]

private structure Scheme where
  x : Nat
  B : H

namespace Scheme
variable (q : Scheme)
private def r (i : Nat) := q.B.fv.sup id + 1 + i
private theorem inj : Injective q.r := by intro i j h; exact Nat.add_left_cancel h
private theorem apart (i : Nat) : q.r i ∉ q.B.fv := by
  intro h
  have := Finset.le_sup (f := id) h
  change q.B.fv.sup id + 1 + i ≤ q.B.fv.sup id at this
  omega

private def idx {n} (l : Letter [1] n) : Fin n :=
  ⟨0,by rw [← l.property]; have h : l.val = 0 := Subsingleton.elim (α := Fin 1) _ _; rw [h]; decide⟩

private def meaning : Interpret := fun l ts => den plain (update E q.x (ts (idx l))) q.B
/- Source atoms belong to a separate copy of the unary signature (Y).
Only those nodes are replaced. In particular, X inside the inserted B
is never traversed. All source variables move above the parameters. -/
private def tr : H → H
  | .atom l ts => q.B.inst q.x ((ts (idx l)).relabel q.r)
  | .equal s t => .equal (s.relabel q.r) (t.relabel q.r)
  | .neg a => (tr a).neg
  | .imp a b => .imp (tr a) (tr b)
  | .all i a => .all (q.r i) (tr a)

private theorem rel (t : T) (σ : S) :
    (t.relabel q.r).subst σ = t.subst (σ ∘ q.r) := by rw [trel,tcomp]; rfl

private theorem upR (σ : S) (i : Nat) : up σ (q.r i) ∘ q.r = up (σ ∘ q.r) i := by
  funext j
  by_cases e : j = i <;> simp [up,e,q.inj.eq_iff]

private theorem trD (a : H) (σ : S) (h : ∀ i ∈ q.B.fv, σ i = V (2*i)) :
    den plain σ (q.tr a) = den q.meaning (σ ∘ q.r) a := by
  induction a generalizing σ with
  | atom l ts =>
    simp only [tr,den,instD,meaning,rel]
    apply depD
    intro i hi
    by_cases e : i = q.x <;> simp [e,h i hi]
  | all i a ih =>
    simp only [tr,den]
    rw [ih,upR]
    intro j hj
    have ne : j ≠ q.r i := fun e => q.apart i (e ▸ hj)
    simp [up,ne,h j hj,shift]
  | _ => simp_all [tr,den,rel]

private theorem alphaTr {a b : H} (h : a.Alpha b) : (q.tr a).Alpha (q.tr b) := by
  rw [alphaD,q.trD a _ (fun _ _ => rfl),q.trD b _ (fun _ _ => rfl)]
  let σ : S := fun i => V (q.r i)
  have he : (a.subst σ).Alpha (b.subst σ) := by
    unfold Formula.Alpha
    rw [toSub,toSub]
    exact congruence _ _ _ _ h (fun _ _ => rfl)
  have e := alphaI q.meaning he
  rw [subD,subD] at e
  exact e

private theorem instTr (a : H) (i : Nat) (t : T) :
    ((q.tr a).inst (q.r i) (t.relabel q.r)).Alpha (q.tr (a.inst i t)) := by
  rw [alphaD,instD,q.trD,q.trD _ E (fun _ _ => rfl),instD,rel]
  · apply depD
    intro j _
    by_cases e : j = i <;> simp [e,q.inj.eq_iff]
  · intro j hj
    exact update_of_ne (fun (e : j = q.r i) => q.apart i (e ▸ hj)) _ _

private theorem freeTr (a : H) (i : Nat) (h : i ∉ a.fv) : q.r i ∉ (q.tr a).fv := by
  induction a with
  | atom l ts =>
    simp only [tr,Formula.fv,Formula.inst,toSub,free]
    rintro ⟨j,hj,hk⟩
    by_cases e : j = q.x
    · simp [FOL.single,e,trel,show ∀ (s : T) (σ : S) (y : Nat),
          y ∈ (s.subst σ).varFinset ↔ ∃ x ∈ s.varFinset, y ∈ (σ x).varFinset from tfree,
          q.inj.eq_iff] at hk
      exact h (by simp [Formula.fv,Formula.toFOL,FOL.Formula.fv]; exact ⟨idx l,hk⟩)
    simp [FOL.single,e] at hk
    exact q.apart i (hk.symm ▸ hj)
  | all j a ih =>
    by_cases e : i = j
    · simp [tr,Formula.fv,Formula.toFOL,FOL.Formula.fv,e]
    exact fun hm => ih (fun hi => h (Finset.mem_erase.mpr ⟨e,hi⟩)) (Finset.mem_erase.mp hm).2
  | _ => simp_all [tr,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv,trel,tfree,q.inj.eq_iff]

end Scheme

private theorem pureD (I : Interpret) {a : H} (h : IsArithmetic a) (σ : S) :
    den I σ a = den plain σ a := by
  induction a generalizing σ <;> simp_all [IsArithmetic,den]

private theorem pureBlock (a : H) (xs : List Nat) (h : IsArithmetic a) :
    IsArithmetic (allBlock xs a) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact ih

local notation "P" => Derives PAX
private theorem castProof {a b : H} (h : P a) (e : a.Alpha b) : P b := by
  obtain ⟨d⟩ := h
  have ha : (a.inst 0 (V 0)).Alpha a := by
    rw [alphaD,instD]
    apply depD
    intro j _
    by_cases e : j = 0 <;> simp [e]
  exact ⟨.mp (.mp (.replace 0 a (V 0) (V 0) a b ha (Eq.trans ha e)) (.refl _)) d⟩

private theorem block {a : H} (xs : List Nat) (h : P a) : P (allBlock xs a) := by
  induction xs with
  | nil => exact h
  | cons i _ ih => obtain ⟨d⟩ := ih; exact ⟨.gen i d⟩

private theorem unBlock {a : H} (xs : List Nat) (h : P (allBlock xs a)) : P a := by
  induction xs with
  | nil => exact h
  | cons i xs ih =>
    obtain ⟨d⟩ := h
    apply ih
    refine ⟨.mp (.inst i (allBlock xs a) (V i) _ ?_) d⟩
    rw [alphaD,instD]
    simp

private def body (i : Nat) (a : H) : H :=
  .imp (.conj (a.inst i zero) (.all i (.imp a (a.inst i (succ (.var i)))))) (.all i a)

namespace Scheme
variable (q : Scheme)

private theorem trBlock (a : H) (xs : List Nat) :
    q.tr (allBlock xs a) = allBlock (xs.map q.r) (q.tr a) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change q.tr (.all i (allBlock xs a)) = Formula.all _ (allBlock (xs.map q.r) _)
    rw [tr,ih]

/- Open the expanded induction axiom for the new matrix. Its successor
instance must agree under the extra binder, before closing parameters. -/
private theorem ind (i : Nat) (a : H) : P (q.tr (body i a)) := by
  have h : P (body (q.r i) (q.tr a)) :=
    unBlock (a := body (q.r i) (q.tr a))
      (xs := (body (q.r i) (q.tr a)).fv.sort (· ≤ ·))
      ⟨.premise (inductionAxiom (q.r i) (q.tr a)) (.inr ⟨_,_,.inl rfl,rfl⟩)⟩
  apply castProof h
  have hz : (zero : T).relabel q.r = zero := by
    simp only [zero,Language.Term.relabel]
    congr 1
    funext j
    exact Fin.elim0 j
  have e₀ := q.instTr a i zero
  rw [hz] at e₀
  rw [alphaD] at e₀ ⊢
  simp only [body,Formula.conj,tr,den,e₀]
  have hfix : ∀ j ∈ q.B.fv, up E (q.r i) j = V (2*j) := by
    intro j hj
    have ne : j ≠ q.r i := fun e => q.apart i (e ▸ hj)
    simp [up,ne,shift]
  have aux : den plain (up E (q.r i)) ((q.tr a).inst (q.r i) (succ (V (q.r i)))) =
      den plain (up E (q.r i)) (q.tr (a.inst i (succ (V i)))) := by
    rw [instD,q.trD (a.inst _ _) _ hfix,instD,q.trD a]
    · apply depD
      intro j _
      by_cases e : j = i <;> simp [e,q.inj.eq_iff,succ,up]
    · intro j hj
      rw [update_of_ne (show j ≠ q.r i from fun e => q.apart i (e ▸ hj))]
      exact hfix j hj
  rw [aux]

private theorem premise (s : Sentence (lang [1])) (h : s ∈ PAX) : P (q.tr s.val) := by
  rcases h with h | ⟨i,a,_,rfl⟩
  · apply castProof (a := s.val) ⟨.premise s (.inl h)⟩
    have ha : IsArithmetic s.val := by
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      apply pureBlock
      simp [qBodies] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Formula.ex,IsArithmetic]
    rw [alphaD,q.trD _ _ (fun _ _ => rfl),pureD q.meaning ha]
    apply depD
    simp [s.property]
  · change P (q.tr (allBlock ((body i a).fv.sort (· ≤ ·)) (body i a)))
    rw [trBlock]
    exact block _ (q.ind i a)

private theorem fill {k} (p : Pattern k) (f : Fin k → H) :
    q.tr (p.fill f) = p.fill (q.tr ∘ f) := by
  induction p <;> simp_all [Pattern.fill,tr]

private theorem transform {a : H} (d : HilbertTree PAX a) : P (q.tr a) := by
  induction d with
  | premise s h => exact q.premise s h
  | taut p f h => rw [fill]; exact ⟨.taut _ _ h⟩
  | inst x a t b h =>
    exact ⟨.inst (q.r x) (q.tr a) (t.relabel q.r) (q.tr b)
      (Eq.trans (q.instTr a x t) (q.alphaTr h))⟩
  | dist x a b h =>
    simp only [tr]
    exact ⟨.dist _ _ _ (q.freeTr a x h)⟩
  | refl t => exact ⟨.refl (t.relabel q.r)⟩
  | replace x a s t b c hs ht =>
    exact ⟨.replace (q.r x) (q.tr a) (s.relabel q.r) (t.relabel q.r) (q.tr b) (q.tr c)
      (Eq.trans (q.instTr a x s) (q.alphaTr hs)) (Eq.trans (q.instTr a x t) (q.alphaTr ht))⟩
  | mp _ _ ih ik =>
    obtain ⟨d⟩ := ih
    obtain ⟨e⟩ := ik
    rw [tr] at d
    exact ⟨.mp d e⟩
  | gen i _ ih => obtain ⟨d⟩ := ih; exact ⟨.gen (q.r i) d⟩

end Scheme

private theorem memD (p : Presentation) (I : Interpret) (σ : S) (i : Nat) :
    den I σ (p.member (V i)) = den plain (fun _ => σ i) p.D := by
  rw [Presentation.member,instD,pureD I p.pureD]
  apply depD
  intro j hj
  have e := Finset.mem_singleton.mp (p.freeD hj)
  simp [e]

private theorem beforeD (p : Presentation) (I : Interpret) (σ : S) (i j : Nat) :
    den I σ (p.before (V i) (V j)) =
    den plain (update (fun _ => σ i) p.right (σ j)) p.R := by
  rw [Presentation.before,subD,pureD I p.pureR]
  apply depD
  intro k hk
  have h := p.freeR hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> simp [FOL.single,p.distinct]

private def mat (p : Presentation) (i j : Nat) (A : H) : H :=
  let prev := Formula.all j ((p.member (V j)).imp
    ((p.before (V j) (V i)).imp (A.inst i (V j))))
  (.imp (.all i ((p.member (V i)).imp (prev.imp A))) (allOn p.member i A))

private theorem testD (p : Presentation) (q : Scheme) (σ : S) (i j m : Nat)
    (hne : i ≠ j) (hm : m ∉ insert q.x q.B.fv) :
    den q.meaning σ (mat p i j (X (V i))) = den plain E (mat p q.x m q.B) := by
  simp only [Finset.mem_insert,not_or] at hm
  have hx := Ne.symm hm.1
  have h₁ : den plain (up E q.x) q.B = den plain (update E q.x (V 1)) q.B := by
    apply depD
    intro k _
    by_cases e : k = q.x <;> simp [up,e,shift]
  have h₂ : den plain (update (up (up E q.x) m) q.x (V 1)) q.B =
      den plain (update E q.x (V 1)) q.B := by
    apply depD
    intro k hk
    have ne : k ≠ m := fun e => hm.2 (e ▸ hk)
    by_cases e : k = q.x <;> simp [up,e,ne,shift]
  simp only [mat,allOn,den,memD,beforeD,instD,X,Scheme.meaning,Language.Term.subst]
  simp only [up,update_self,update_of_ne hne,update_of_ne hx,Language.Term.relabel] at h₁ h₂ ⊢
  rw [h₁,h₂]

private def other (i : Nat) (a : H) := (insert i a.fv).sup id + 1
private theorem otherFresh (i : Nat) (a : H) : other i a ∉ insert i a.fv :=
  fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)

theorem instances (p : Presentation) (h : Proves PAX p.test) (x : Nat) (B : H) :
    Proves PAX (p.TI x B) := by
  let q : Scheme := ⟨x,B⟩
  let j := other 0 (X (V 0))
  let a := mat p 0 j (X (V 0))
  let b := mat p x (other x B) B
  obtain ⟨d⟩ := unBlock (a := a) (a.fv.sort (· ≤ ·)) h
  change P (allBlock (b.fv.sort (· ≤ ·)) b)
  apply block
  apply castProof (q.transform d)
  rw [alphaD,q.trD _ _ (fun _ _ => rfl)]
  exact testD p q _ 0 j (other x B)
    (fun e => otherFresh 0 (X (V 0)) (Finset.mem_insert.mpr (.inl e.symm))) (otherFresh x B)

open Deductions
private def Arrow (a b : F) := ∃ d, Checks false [] d (a.imp b)

private theorem sameArrow (a : F) : Arrow a a :=
  ⟨_,.lam (i := 0) (by simp [Available]) (.hyp (.head _))⟩

private theorem useArrow {a b : F} (h : Arrow a b) (Γ : Context (lang [1]) true)
    (hd : Distinct Γ) : ∃ d, Checks false Γ d (a.imp b) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨_,_,_,e⟩ := Insertion.weakening (p := d) ⟨by simp [Distinct],h⟩ hd (by simp) 0
  exact ⟨_,e⟩

private theorem arrImp {a b c d : F} (h : Arrow c a) (k : Arrow b d) :
    Arrow (a.imp b) (c.imp d) := by
  let Γ : Context (lang [1]) true := [(1,c),(0,a.imp b)]
  have hd : Distinct Γ := by simp [Distinct,Γ]
  obtain ⟨_,u⟩ := useArrow h Γ hd
  obtain ⟨_,v⟩ := useArrow k Γ hd
  exact ⟨_,.lam (i := 0) (by simp [Available]) (.lam (i := 1) (by simp [Available])
    (.app v (.app (.hyp (.tail _ (.head _))) (.app u (.hyp (.head _))))))⟩

private theorem arrAll {a b : F} (i : Nat) (h : Arrow a b) :
    Arrow (.all i a) (.all i b) := by
  obtain ⟨d,u⟩ := useArrow h [(0,.all i a)] (by simp [Distinct])
  have e (c : F) : c.inst i (V i) = c := by simp [FOL.Formula.inst,FOL.single,identity]
  have v : Checks false [(0,.all i a)] (.spec (.hyp 0) (V i)) a := by
    simpa only [e] using Checks.spec (V i)
      (show Checks false [(0,.all i a)] (.hyp 0) (.all i a) from .hyp (.head _))
  refine ⟨_,.lam (i := 0) (by simp [Available]) (.gen (a := i) (p := .app d (.spec (.hyp 0) (V i)))
    (by simp [Fresh,FOL.Formula.fv]) (by simp [FOL.Formula.fv]) ?_)⟩
  rw [e]
  exact .app u v

private theorem curryArrow (a b c : F) (k : Bool) :
    Arrow (if k then (a.conj b).imp c else a.imp (b.imp c))
      (if !k then (a.conj b).imp c else a.imp (b.imp c)) := by
  cases k
  · exact ⟨_,.lam (i := 0) (by simp [Available]) (.lam (i := 1) (by simp [Available])
      (.app (.app (.hyp (.tail _ (.head _))) (.fst (.hyp (.head _)))) (.snd (.hyp (.head _)))))⟩
  · exact ⟨_,.lam (i := 0) (by simp [Available]) (.lam (i := 1) (by simp [Available])
      (.lam (i := 2) (by simp [Available]) (.app (.hyp (.tail _ (.tail _ (.head _))))
        (.pair (.hyp (.tail _ (.head _))) (.hyp (.head _))))))⟩

theorem bridge (params : List Nat) (x y : Nat) (D E' R A B : F) (b : Bool) :
    Deductions.Derives false ∅
      ((inductionForm b params x y D E' R A B).imp
       (inductionForm (!b) params x y D E' R A B)) := by
  have h : Arrow (inductionForm b params x y D E' R A B)
      (inductionForm (!b) params x y D E' R A B) := by
    induction params with
    | nil =>
      exact arrImp (arrAll x (arrImp (sameArrow D)
        (arrImp (arrAll y (curryArrow E' R B b)) (sameArrow A)))) (sameArrow _)
    | cons i _ ih => exact arrAll i ih
  obtain ⟨d,hd⟩ := h
  exact ⟨[],by simp,⟨d,by simp [Distinct],hd⟩⟩

end PC2D1.FND04.PredicateSub
