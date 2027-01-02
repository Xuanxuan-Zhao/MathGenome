import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PredicateSub
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_06
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C06_07
open Arithmetic Negative NegativeArithmetic Deductions FOL
open InductionOrders
open private Negative.genSelf Negative.specializeSelf from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_04
open private Negative.classicalRules from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C06_05

private theorem models (A : F) : HA.PAX ∅ A ↔
    ∀ (M : Type) [(lang [1]).Structure M] [Nonempty M], Hilbert.Models PAX M →
      ∀ ρ : Nat → M, A.Realize ρ := by
  constructor
  · intro h M st ne m
    exact ClassicalBridge.sound (scope := .expanded) (fun _ => Or.inl rfl) m h
  intro h
  apply ClassicalBridge.pax A |>.mpr
  apply ClassicalBridge.stripH ((expand A).fv.sort (· ≤ ·))
  apply (Hilbert.complete PAX (close (expand A))).mpr
  intro M st ne m
  exact (ClassicalBridge.closeSat _).mpr fun ρ => (Hilbert.truth A ρ).2.mpr (h M m ρ)

section
variable {M : Type} [(lang [1]).Structure M] [Nonempty M]

private theorem expandSub (A : F) (σ : Nat → Tm [1]) (ρ : Nat → M) :
    ((expand A).subst σ).toFOL.Realize ρ ↔ (A.subst σ).Realize ρ := by
  rw [Hilbert.toSub,SubProof.sat,SubProof.sat]
  exact (Hilbert.truth A _).2

private theorem readTI (p : Data) (x : Nat) (A : F) :
    (∀ ρ : Nat → M, (p.order.TI x (expand A)).val.toFOL.Realize ρ) ↔
    ∀ ρ : Nat → M, (TI p x A).Realize ρ := by
  unfold Presentation.TI tiOn TI HA.universalClosure
  rw [ClassicalBridge.closeSat]
  change _ ↔ ∀ ρ : Nat → M, (ClassicalBridge.block _ _).Realize ρ
  rw [ClassicalBridge.blockSat]
  simp only [progOn, allOn, expandFree, body, PredicateSub.inductionForm,
    List.foldr_nil, ite_true, Presentation.member, Presentation.before, Data.order,
    HilbertSyntax.Formula.toFOL, Formula.Realize, HilbertSyntax.Formula.inst,
    Formula.inst, expandSub, (Hilbert.truth A _).2, and_imp]
end

theorem hilbertTI (p : Data) (x : Nat) (A : F) :
    HA.PAX ∅ (TI p x A) ↔ HilbertSyntax.Proves PAX (p.order.TI x (expand A)) := by
  rw [models,Hilbert.complete]
  exact ⟨fun h M st ne m => (readTI p x A).mpr (h M m),
    fun h M st ne m => (readTI p x A).mp (h M m)⟩

theorem instances : Expected.instances := by
  intro p h x A
  exact (hilbertTI p x A).mpr (PredicateSub.instances p.order
    ((hilbertTI p 0 (HA.X (.var 0))).mp h) x (expand A))

theorem backward : Expected.backward := by
  intro p h
  let X := HA.X (.var 0)
  have hn : HA.NegativeX X.neg.neg := .imp (.base ⟨_,rfl⟩) .bot
  obtain ⟨G,hg,⟨⟨d,hd,e⟩⟩⟩ := h 0 X.neg.neg hn
  have hc : HA.PAX ∅ (TI p 0 X.neg.neg) := ⟨G,hg,⟨⟨d,hd,Negative.classicalRules e⟩⟩⟩
  apply (models _).mpr
  intro M st ne m
  have r := (models _).mp hc M m
  unfold TI HA.universalClosure at r ⊢
  apply (ClassicalBridge.blockSat _ _).mpr
  have t := (ClassicalBridge.blockSat _ _).mp r
  simpa [body, PredicateSub.inductionForm, Formula.neg, Formula.fv,
    Formula.inst, Formula.subst, Formula.Realize] using t

variable {A B C D : F}
private theorem closedAx (h : A ∈ HA.axioms [1] ∪ (∅ : Set F)) : A.fv = ∅ := by
  rcases h with (h | ⟨x,Y,rfl⟩) | h
  · obtain ⟨s,_,e⟩ := (ClassicalBridge.baseMem A).mpr (.inl h)
    exact e ▸ (show s.val.toFOL.fv = ∅ from s.property)
  · exact ClassicalBridge.blockClosed _
  · exact False.elim h

private theorem genH (x : Nat) (h : HA.HAX ∅ A) : HA.HAX ∅ (.all x A) := by
  obtain ⟨G,hg,⟨⟨d,hd,e⟩⟩⟩ := h
  exact ⟨G,hg,⟨⟨_,hd,Negative.genSelf (by
    intro i hi
    rw [closedAx (hg i hi)]
    simp) e⟩⟩⟩

private theorem closure (A : F) : HA.HAX ∅ (HA.universalClosure A) ↔ HA.HAX ∅ A := by
  unfold HA.universalClosure
  generalize A.fv.sort (· ≤ ·) = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [← ih]
    refine ⟨?_,genH x⟩
    rintro ⟨G,hg,⟨⟨d,hd,e⟩⟩⟩
    exact ⟨G,hg,⟨⟨_,hd,Negative.specializeSelf (x := x) e⟩⟩⟩

private theorem subH (h : HA.HAX ∅ A) (σ : Nat → Tm [1]) : HA.HAX ∅ (A.subst σ) := by
  obtain ⟨G,hg,⟨⟨d,hd,e⟩⟩⟩ := h
  obtain ⟨_,_,t⟩ := Insertion.parameters (p := d) (Γ := G) (A := A) (k := false) ⟨hd,e⟩ σ 0
  let S : Set F := HA.axioms [1] ∪ ∅
  apply cutSet (S := (fun a : F => a.subst σ) '' S)
    ⟨_,fun _ hu => by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      exact ⟨_,hg j hj,rfl⟩,⟨⟨_,t⟩⟩⟩
  rintro _ ⟨a,ha,rfl⟩
  have eq := SubProof.congruence a a FirstOrder.Language.Term.var σ rfl
    (by rw [closedAx ha]; simp)
  rw [SubProof.identity] at eq
  exact ⟨[(0,a)],by simpa [S] using ha,⟨⟨_,by simp [Distinct],.alpha (.hyp (.head _)) eq⟩⟩⟩

private theorem logicH (h : ∃ d, Checks false [] d A) : HA.HAX ∅ A :=
  ⟨[],by simp,⟨⟨_,by simp [Distinct],h.choose_spec⟩⟩⟩

private theorem arrow (f : HA.HAX ∅ (C.imp A)) (g : HA.HAX ∅ (B.imp D)) :
    HA.HAX ∅ ((A.imp B).imp (C.imp D)) := by
  refine modus (modus (logicH ?_) f) g
  exact ⟨_,.lam (i := 0) (by simp [Available]) (.lam (i := 1) (by simp [Available])
    (.lam (i := 2) (by simp [Available]) (.lam (i := 3) (by simp [Available])
    (.app (.hyp (.tail _ (.tail _ (.head _)))) (.app (.hyp (.tail _ (.head _)))
      (.app (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _))))))))⟩

private theorem pairH (f : HA.HAX ∅ (A.imp C)) (g : HA.HAX ∅ (B.imp D)) :
    HA.HAX ∅ ((A.conj B).imp (C.conj D)) := by
  refine modus (modus (logicH ?_) f) g
  exact ⟨_,.lam (i := 0) (by simp [Available]) (.lam (i := 1) (by simp [Available])
    (.lam (i := 2) (by simp [Available]) (.pair
      (.app (.hyp (.tail _ (.tail _ (.head _)))) (.fst (.hyp (.head _))))
      (.app (.hyp (.tail _ (.head _))) (.snd (.hyp (.head _)))))))⟩

private theorem allH (x : Nat) (f : HA.HAX ∅ (A.imp B)) :
    HA.HAX ∅ ((A.all x).imp (B.all x)) := by
  refine modus (logicH ?_) (genH x f)
  exact ⟨_,.lam (i := 0) (by simp [Available]) (.lam (i := 1) (by simp [Available])
    (Negative.genSelf (by simp [Fresh, Formula.fv])
      (.app (Negative.specializeSelf (x := x) (.hyp (.tail _ (.head _))))
        (Negative.specializeSelf (x := x) (.hyp (.head _))))))⟩

private def Bi (A B : F) := HA.HAX ∅ (A.imp B) ∧ HA.HAX ∅ (B.imp A)

private theorem Bi.refl (A : F) : Bi A A := by
  have h : HA.HAX ∅ (A.imp A) :=
    logicH ⟨_,.lam (i := 0) (by simp [Available]) (.hyp (.head _))⟩
  exact ⟨h,h⟩

private theorem Bi.sub (h : Bi A B) (σ : Nat → Tm [1]) : Bi (A.subst σ) (B.subst σ) :=
  ⟨subH h.1 σ,subH h.2 σ⟩
private theorem Bi.imp (h : Bi A B) (k : Bi C D) : Bi (A.imp C) (B.imp D) :=
  ⟨arrow h.2 k.1,arrow h.1 k.2⟩
private theorem Bi.conj (h : Bi A B) (k : Bi C D) : Bi (A.conj C) (B.conj D) :=
  ⟨pairH h.1 k.1,pairH h.2 k.2⟩
private theorem Bi.all (x : Nat) (h : Bi A B) : Bi (A.all x) (B.all x) :=
  ⟨allH x h.1,allH x h.2⟩

private theorem transfer (p q : Data) (a : p.arg = q.arg) (l : p.left = q.left)
    (r : p.right = q.right) (d : Bi q.D (translate p.D)) (e : Bi q.R (translate p.R))
    (h : scheme p) : restricted q := by
  intro x A hn
  have b : Bi A (translate A) := negativeXEquiv A hn
  have t := (NegativeArithmetic.comparison ∅ _).mp (h x A)
  rw [Set.image_empty,TI,translateClosure] at t
  apply (closure _).mpr
  suffices eq : Bi (body q x A) (translate (body p x A)) from
    modus eq.2 ((closure _).mp t)
  simp only [body,PredicateSub.inductionForm,List.foldr_nil,ite_true,translate,
    Formula.inst,Negative.substitution,a,l,r]
  exact Bi.imp (Bi.all x (Bi.imp (d.sub _) (Bi.imp
    (Bi.all _ (Bi.imp ((d.sub _).conj (e.sub _)) (b.sub _))) b)))
    (Bi.all x (Bi.imp (d.sub _) b))

section Inclusion
open FirstOrder.Language (Term)
private theorem termFree (t : Tm []) : (liftTerm t).varFinset = t.varFinset := by
  induction t <;> simp [liftTerm,Term.varFinset, *]

private theorem termSub (t : Tm []) (σ : Nat → Tm []) :
    liftTerm (t.subst σ) = (liftTerm t).subst (liftTerm ∘ σ) := by
  induction t <;> simp [liftTerm,Term.subst, *]

private theorem termRel (t : Tm []) (σ : Nat → Nat) :
    liftTerm (t.relabel σ) = (liftTerm t).relabel σ := by
  induction t <;> simp [liftTerm,Term.relabel, *]

private theorem formFree (a : HA.Form []) : (liftForm a).fv = a.fv := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | _ => simp [liftForm,Formula.fv,termFree, *]

private theorem formCode (a : HA.Form []) (xs : List Nat) :
    liftForm (a.alphaCode xs) = (liftForm a).alphaCode xs := by
  induction a generalizing xs with
  | atom r => exact Fin.elim0 r.val
  | _ => simp [liftForm,Formula.alphaCode,termRel, *]

private theorem liftUpdate (σ : Nat → Tm []) (x : Nat) (t : Tm []) :
    liftTerm ∘ Function.update σ x t = Function.update (liftTerm ∘ σ) x (liftTerm t) := by
  funext i
  by_cases e : i = x <;> simp [e]

private theorem liftBinder (a : HA.Form []) (x : Nat) (σ : Nat → Tm []) :
    (liftForm a).binderName x (liftTerm ∘ σ) = a.binderName x σ := by
  have e : (fun y => (liftTerm ∘ σ) y |>.varFinset) = (fun y => (σ y).varFinset) :=
    funext fun y => termFree (σ y)
  unfold Formula.binderName
  rw [formFree,e]

private theorem formSub (a : HA.Form []) (σ : Nat → Tm []) :
    liftForm (a.subst σ) = (liftForm a).subst (liftTerm ∘ σ) := by
  induction a generalizing σ with
  | atom r => exact Fin.elim0 r.val
  | _ => simp [liftForm,Formula.subst,termSub,liftBinder,
      liftUpdate,liftTerm, *]

private theorem formInst (a : HA.Form []) (x : Nat) (t : Tm []) :
    liftForm (a.inst x t) = (liftForm a).inst x (liftTerm t) := by
  rw [Formula.inst,formSub,Formula.inst,single,liftUpdate]
  rfl

private theorem formNeg (a : HA.Form []) :
    liftForm (translate a) = translate (liftForm a) := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | _ => simp [translate,Formula.neg,liftForm, *]

private def ctx (G : Context (lang []) true) : Context (lang [1]) true :=
  G.map fun i => (i.1,liftForm i.2)

private theorem av {G : Context (lang []) true} {i} (h : Available i G) : Available i (ctx G) := by
  unfold Available ctx
  rw [List.map_map]
  exact h

private theorem fr {G : Context (lang []) true} {x} (h : Fresh x G) : Fresh x (ctx G) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  simpa only [formFree] using h j hj

private theorem liftChecks {G : Context (lang []) true} {d a} (h : Checks false G d a) :
    ∃ q, Checks false (ctx G) q (liftForm a) := by
  induction h with
  | hyp h => exact ⟨_,.hyp (List.mem_map.mpr ⟨_,h,rfl⟩)⟩
  | pair _ _ f g => exact ⟨_,.pair f.choose_spec g.choose_spec⟩
  | fst _ f => exact ⟨_,.fst f.choose_spec⟩
  | snd _ f => exact ⟨_,.snd f.choose_spec⟩
  | inl _ f => exact ⟨_,.inl f.choose_spec⟩
  | inr _ f => exact ⟨_,.inr f.choose_spec⟩
  | split _ hi _ hj _ u f g => exact ⟨_,.split u.choose_spec (av hi) f.choose_spec (av hj) g.choose_spec⟩
  | lam hi _ f => exact ⟨_,.lam (av hi) f.choose_spec⟩
  | app _ _ f g => exact ⟨_,.app f.choose_spec g.choose_spec⟩
  | abort _ f => exact ⟨_,.abort f.choose_spec⟩
  | gen hf hb _ f =>
    rw [formInst,liftTerm] at f
    exact ⟨_,.gen (fr hf) (by simpa only [Formula.fv,formFree] using hb) f.choose_spec⟩
  | spec t _ f =>
    rw [formInst]
    exact ⟨_,.spec _ f.choose_spec⟩
  | pack _ f =>
    rw [formInst] at f
    exact ⟨_,.pack f.choose_spec⟩
  | unpack _ hf hb hc hi _ u f =>
    simp only [ctx,List.map_cons,formInst,liftTerm] at f
    exact ⟨_,.unpack u.choose_spec (fr hf) (by simpa only [Formula.fv,formFree] using hb)
      (by simpa only [formFree] using hc) (av hi) f.choose_spec⟩
  | raa he => cases he
  | refl h t => exact ⟨_,.refl h (liftTerm t)⟩
  | replace h _ _ u f =>
    rw [formInst] at f ⊢
    exact ⟨_,.replace h u.choose_spec f.choose_spec⟩
  | alpha _ h f =>
    exact ⟨_,.alpha f.choose_spec (by
      unfold Formula.Alpha
      rw [← formCode,← formCode,h])⟩

private theorem liftClosure (a : HA.Form []) :
    liftForm (HA.universalClosure a) = HA.universalClosure (liftForm a) := by
  unfold HA.universalClosure
  rw [formFree]
  generalize a.fv.sort (· ≤ ·) = xs
  induction xs <;> simp [liftForm, *]

private theorem liftZero : liftTerm zero = zero := by
  simp only [zero,liftTerm]
  congr 1
  funext i
  exact Fin.elim0 i

private theorem liftTermVar (x : Nat) : liftTerm (.var x) = .var x := rfl
private theorem liftSucc (t : Tm []) : liftTerm (succ t) = succ (liftTerm t) := rfl
private theorem liftAdd (s t : Tm []) : liftTerm (add s t) = add (liftTerm s) (liftTerm t) := by
  simp [add,liftTerm,apply_ite liftTerm]
private theorem liftMul (s t : Tm []) : liftTerm (mul s t) = mul (liftTerm s) (liftTerm t) := by
  simp [mul,liftTerm,apply_ite liftTerm]

private theorem liftAx {a : HA.Form []} (h : a ∈ HA.axioms []) :
    liftForm a ∈ HA.axioms [1] := by
  rcases h with h | ⟨x,b,rfl⟩
  · left
    have eq : (HA.basic []).map liftForm = HA.basic [1] := by simp [HA.basic,Formula.neg,liftForm,liftZero,liftSucc,liftAdd,liftMul,liftTermVar]
    rw [← eq]
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  · right
    refine ⟨x,liftForm b,?_⟩
    simp only [HA.inductionAxiom,liftClosure,liftForm,formInst]
    rw [liftZero,liftSucc,liftTermVar]

theorem liftHA {a : HA.Form []} (h : HA.HA ∅ a) : HA.HAX ∅ (liftForm a) := by
  obtain ⟨G,hg,⟨⟨d,hd,e⟩⟩⟩ := h
  refine ⟨ctx G,?_,⟨⟨_,?_,(liftChecks e).choose_spec⟩⟩⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact .inl (liftAx (by simpa using hg j hj))
  · unfold Distinct ctx
    rw [List.map_map]
    exact hd

private theorem agrees (h : agreement A) : Bi A (translate A) := by
  obtain ⟨a,rfl,f,g⟩ := h
  simpa only [Bi,liftForm,formNeg] using And.intro (liftHA f) (liftHA g)
end Inclusion

theorem forward : Expected.forward := by
  intro p hd hr
  exact transfer p p rfl rfl rfl (agrees hd) (agrees hr)

private theorem pureTranslation (A : F) (h : IsArithmetic (expand A)) :
    IsArithmetic (expand (translate A)) := by
  induction A with
  | imp a b i j =>
    have ab : IsArithmetic (expand a) ∧ IsArithmetic (expand b) := by
      cases b <;> simp_all [expand,HilbertSyntax.Formula.expand,IsArithmetic,
        HilbertSyntax.Formula.falsum]
    have u := i ab.1
    have v := j ab.2
    rw [translate]
    generalize translate b = c at v ⊢
    cases c <;> simp_all [expand,HilbertSyntax.Formula.expand,IsArithmetic]
  | _ => simp_all [expand,translate,Formula.neg,HilbertSyntax.Formula.expand,
      HilbertSyntax.Formula.conj,HilbertSyntax.Formula.disj,HilbertSyntax.Formula.falsum,
      HilbertSyntax.Formula.ex,IsArithmetic]

def translated (p : Data) : Data :=
  ⟨translate p.D, translate p.R, p.arg, p.left, p.right, p.distinct,
    pureTranslation _ p.pureD, pureTranslation _ p.pureR,
    by rw [Negative.free]; exact p.freeD, by rw [Negative.free]; exact p.freeR⟩

theorem translatedScheme (p : Data) : scheme p → restricted (translated p) :=
  transfer p _ rfl rfl rfl (Bi.refl _) (Bi.refl _)

private theorem sameTruth {M : Type} [(lang [1]).Structure M] [Nonempty M]
    (A : F) (ρ : Nat → M) :
    (expand (translate A)).toFOL.Realize ρ ↔ (expand A).toFOL.Realize ρ := by
  rw [(Hilbert.truth _ _).2,(Hilbert.truth _ _).2]
  obtain ⟨⟨⟨_,_,u⟩⟩,⟨⟨_,_,v⟩⟩⟩ := Negative.recovery A
  exact ⟨ClassicalBridge.soundChecks v ρ (by simp [ClassicalBridge.Holds]),
    ClassicalBridge.soundChecks u ρ (by simp [ClassicalBridge.Holds])⟩

private theorem transportType (S T : Set Nat) (r s : Nat → Nat → Prop)
    (hd : S = T) (hr : r = s)
    (h : IsWellOrder S (fun a b => r a.val b.val)) :
    ∃ k : IsWellOrder T (fun a b => s a.val b.val),
      @Ordinal.type T (fun a b => s a.val b.val) k =
        @Ordinal.type S (fun a b => r a.val b.val) h := by
  subst T s
  exact ⟨h,rfl⟩

theorem sameType (p : Data) (h : p.order.Ordered) :
    ∃ k : (translated p).order.Ordered,
      (translated p).order.otp k = p.order.otp h := by
  apply transportType p.order.domain (translated p).order.domain p.order.precedes
    (translated p).order.precedes _ _ h
  · ext n
    letI := standardExpansion [1] (fun _ _ => False)
    exact (sameTruth p.D (Function.update (fun _ => 0) p.arg n)).symm
  · funext m n
    letI := standardExpansion [1] (fun _ _ => False)
    exact propext (sameTruth p.R
      (Function.update (Function.update (fun _ => 0) p.left m) p.right n)).symm

theorem ordinals : Expected.ordinals := by
  apply Set.ext
  intro o
  constructor
  · rintro ⟨⟨p,h,t⟩,rfl⟩
    obtain ⟨k,e⟩ := sameType p h
    exact ⟨⟨translated p,k,translatedScheme p (instances p t)⟩,e⟩
  · rintro ⟨⟨p,h,t⟩,rfl⟩
    exact ⟨⟨p,h,backward p t⟩,rfl⟩

private theorem lub (Q : Data → Prop) : IsLUB (types Q) (sSup (types Q)) := by
  unfold types
  exact isLUB_csSup' Ordinal.bddAbove_of_small

theorem suprema : Expected.suprema :=
  ⟨lub _,lub _,congrArg sSup (show types test = types restricted from ordinals)⟩

end PC2D1.FND04.C06_07
