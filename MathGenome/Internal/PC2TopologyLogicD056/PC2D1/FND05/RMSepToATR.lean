import Mathlib.Tactic.FinCases
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSepToATR
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMWellOrder

namespace PC2D1.FND05.RMSepToATR
open PC2D1.FND04 TwoSort RM RMRecords Henkin Function RMGraphs
open RMLogic.Derivation
open FirstOrder.Language (Term)
open private ren from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRecords
open private code liftSet unchanged idleTerm from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private evenLift tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
open FOL.Formula (leafCode)
noncomputable section
set_option maxHeartbeats 800000
local infixr:40 " ⇒ₒ " => Formula.imp
abbrev Base := RCA0 ∪ analyticSeparation
local notation "D" => Derives Base

private theorem renS (a : Formula) (i j : Nat) (hj : j ∉ a.fs) :
    (Formula.allSet j (a.instSet i j)).Alpha (.allSet i a) := by
  have r := code a v v id id [] [] [i] [i] (fun z _ => (evenLift v z).symm)
    (fun z _ => by by_cases h : z = i <;> simp [leafCode,liftSet,h])
  rw [show v = (Term.var : Nat → Tm) from rfl, unchanged] at r
  unfold Formula.Alpha
  simp only [Formula.alphaCode,Formula.instSet]
  congr 1
  refine (code a v v (update id i j) id [] [] [i] [j]
    (fun z _ => (evenLift v z).symm) ?_).trans r.symm
  intro z hz
  have h : z ≠ j := fun e => hj (e ▸ hz)
  by_cases e : z = i <;> simp [e,h,leafCode,liftSet]

variable {p a b : Formula}
private theorem base (d : Derives RCA0 a) : D a := RMLogic.weaken Set.subset_union_left d
private theorem logic (h : ∀ w : World, w.holds a) : D a := base (complete _ h)
private theorem cut (h : D (a ⇒ₒ b)) (k : D a) : D b := ⟨.mp h.some k.some⟩
private theorem chain (h : D (a ⇒ₒ b)) (k : D (p ⇒ₒ a)) : D (p ⇒ₒ b) := by
  refine cut (cut (logic ?_) h) k
  intro w
  simp only [w.imp]
  exact fun f g => f ∘ g

private def test : Formula → Formula → Prop
  | .all i b, q => ∃ t, D (q ⇒ₒ (b.inst i t).neg)
  | .allSet i b, q => ∃ u, D (q ⇒ₒ (b.instSet i u).neg)
  | _, _ => True

private theorem challenge (h : ¬ D (p ⇒ₒ a)) :
    ∃ b, ¬ D (p ⇒ₒ b) ∧ D (a ⇒ₒ b) ∧ test a (.conj p b.neg) := by
  have simple : test a (.conj p a.neg) → ∃ b, ¬ D (p ⇒ₒ b) ∧ D (a ⇒ₒ b) ∧ test a (.conj p b.neg) :=
    fun t => ⟨a,h,base (assumeD _),t⟩
  cases a with
  | all i b =>
    let j := fresh (p.fv ∪ b.fv)
    have e : j ∉ p.fv ∪ b.fv := fun k => lt_irrefl j (freshGt _ _ k)
    simp only [Finset.mem_union,not_or] at e
    refine ⟨b.inst i (v j),fun d => h ?_,⟨.inst _ _ _ _ rfl⟩,v j,base (rightD ..)⟩
    exact chain (base (alphaImp (ren b i j e.2))) ⟨.mp (.dist j _ _ e.1) (.gen j d.some)⟩
  | allSet i b =>
    let j := fresh (p.fs ∪ b.fs)
    have e : j ∉ p.fs ∪ b.fs := fun k => lt_irrefl j (freshGt _ _ k)
    simp only [Finset.mem_union,not_or] at e
    refine ⟨b.instSet i j,fun d => h ?_,⟨.instSet _ _ _ _ rfl⟩,j,base (rightD ..)⟩
    exact chain (base (alphaImp (renS b i j e.2))) ⟨.mp (.distSet j _ _ e.1) (.genSet j d.some)⟩
  | _ => exact simple trivial

private abbrev Condition := {p : Formula // ¬ D p.neg}
private def Step (p : Condition) (a : Formula) (q : Condition) :=
  D (q.val ⇒ₒ p.val) ∧ (D (q.val ⇒ₒ a) ∨ D (q.val ⇒ₒ a.neg) ∧ test a q.val)

private theorem stepExists (p : Condition) (a : Formula) : ∃ q, Step p a q := by
  by_cases h : D (p.val ⇒ₒ a)
  · exact ⟨p,base (assumeD _),Or.inl h⟩
  obtain ⟨b,k,d,t⟩ := challenge h
  have ok : ¬ D (Formula.conj p.val b.neg).neg := by
    intro e
    apply k
    refine cut (logic ?_) e
    intro w
    simp [w.imp,w.neg,w.conj]
  refine ⟨⟨_,ok⟩,base (leftD ..),Or.inr ⟨cut (logic ?_) d,t⟩⟩
  intro w
  simp only [w.imp,w.neg,w.conj]
  exact fun f g x => g.2 (f x)

structure Full (w : World) : Prop where
  th : ∀ {a}, D a → w.holds a
  sets : ∀ i a, w.holds (.allSet i a) ↔ ∀ u, w.holds (a.instSet i u)


/-- A failed derivation gives a sequence of consistent conditions. At each
negative universal decision the new condition also names a counterexample,
for either sort. The limit therefore has both witness properties. -/
private theorem fullProof (goal : Formula) (proof : ∀ w, Full w → w.holds goal) : D goal := by
  classical
  by_contra fail
  have start : ¬ D goal.neg.neg := by
    intro e
    exact fail (cut (logic (by intro w; simp [w.imp,w.neg])) e)
  have : Nonempty Formula := ⟨goal⟩
  obtain ⟨f,sur⟩ := exists_surjective_nat Formula
  let c : Nat → Condition := Nat.rec ⟨_,start⟩ fun n p => (stepExists p (f n)).choose
  have step (n) : Step (c n) (f n) (c (n+1)) := (stepExists ..).choose_spec
  have mono {i j : Nat} (l : i ≤ j) : D ((c j).val ⇒ₒ (c i).val) := by
    induction l with
    | refl => exact base (assumeD _)
    | step _ ih => exact chain ih (step _).1
  let H := fun a => ∃ n, D ((c n).val ⇒ₒ a)
  have closed : ∀ {a}, D a → H a := by
    intro a d
    exact ⟨0,cut (logic (by intro w; simp only [w.imp]; exact fun x _ => x)) d⟩
  have useH : ∀ {a b}, H (a ⇒ₒ b) → H a → H b := by
    rintro a b ⟨i,d⟩ ⟨j,e⟩
    refine ⟨max i j,cut (cut (logic ?_) (chain d (mono (le_max_left i j)))) (chain e (mono (le_max_right i j)))⟩
    intro w
    simp only [w.imp]
    exact fun f g x => f x (g x)
  have miss (a) (k : ¬ H a) : H a.neg ∧ ∃ n, test a (c n).val := by
    obtain ⟨i,rfl⟩ := sur a
    obtain ⟨d,e⟩ := (step i).2.resolve_left (fun h => k ⟨i+1,h⟩)
    exact ⟨⟨i+1,d⟩,i+1,e⟩
  have neg (a) : H a.neg ↔ ¬ H a := by
    refine ⟨?_,fun k => (miss a k).1⟩
    rintro ⟨i,d⟩ ⟨j,e⟩
    apply (c (max i j)).property
    refine cut (cut (logic ?_) (chain d (mono (le_max_left i j)))) (chain e (mono (le_max_right i j)))
    intro w
    simp only [w.imp,w.neg]
    exact fun f g x => f x (g x)
  have imp (a b) : H (a ⇒ₒ b) ↔ (H a → H b) := by
    refine ⟨useH,fun k => ?_⟩
    by_cases e : H a
    · exact useH (closed (logic (by intro w; simp only [w.imp]; exact fun x _ => x))) (k e)
    exact useH (closed (logic (by intro w; simp only [w.imp,w.neg]; exact fun x y => (x y).elim))) ((neg a).mpr e)
  have num (i b) : H (.all i b) ↔ ∀ t, H (b.inst i t) := by
    refine ⟨fun e t => useH (closed ⟨.inst i b t _ rfl⟩) e,fun e => ?_⟩
    by_contra k
    obtain ⟨n,t,d⟩ := (miss _ k).2
    exact (neg _).mp ⟨n,d⟩ (e t)
  have sets (i b) : H (.allSet i b) ↔ ∀ u, H (b.instSet i u) := by
    refine ⟨fun e u => useH (closed ⟨.instSet i b u _ rfl⟩) e,fun e => ?_⟩
    by_contra k
    obtain ⟨n,u,d⟩ := (miss _ k).2
    exact (neg _).mp ⟨n,d⟩ (e u)
  let w : World := ⟨H,fun d => closed (base d),neg,imp,num⟩
  exact (neg goal).mp ⟨0,base (assumeD _)⟩ (proof w ⟨closed,sets⟩)

variable (w : World)
local notation "N" => World.Num w
open RMWellOrder (M sm)
/-- Only extensions of set names in the term model belong to the set sort. -/
def setsOf := Set.range (fun u => {x : N | M w u x})
abbrev Obj := ↥(setsOf w)
def obj (u : Nat) : Obj w := ⟨_,u,rfl⟩
instance : Nonempty (Obj w) := ⟨obj w 0⟩
theorem ontoObj : Surjective (obj w) := by
  rintro ⟨_,u,rfl⟩
  exact ⟨u,rfl⟩

open Arithmetic (Op)
def op : {n : Nat} → Op n → (Fin n → N) → N
  | _, .zero, _ => 0
  | _, .succ, f => f 0 + 1
  | _, .add, f => f 0 + f 1
  | _, .mul, f => f 0 * f 1
scoped instance : (Arithmetic.lang []).Structure N where
  funMap := op w
  RelMap := fun _ _ => False

theorem valTm (t : Tm) (σ : Nat → Tm) :
    w.val (t.subst σ) = t.realize (w.val ∘ σ) := by
  induction t with
  | var => rfl
  | @func n f ts ih =>
    change Op n at f
    cases f
    · simp only [Term.subst]
      change w.val _ = w.val Arithmetic.zero
      unfold Arithmetic.zero
      congr 2
      funext i
      exact Fin.elim0 i
    · have e : (fun i => (ts i).subst σ) = fun _ => (ts 0).subst σ := funext fun i => by fin_cases i; rfl
      simp only [Term.subst,e]
      exact (w.valSucc _).trans (congrArg (· + 1) (ih 0))
    · have e : (fun i => (ts i).subst σ) = fun i => if i.val = 0 then (ts 0).subst σ else (ts 1).subst σ :=
        funext fun i => by fin_cases i <;> rfl
      simp only [Term.subst,e]
      exact congrArg₂ (· + ·) (ih 0) (ih 1)
    · have e : (fun i => (ts i).subst σ) = fun i => if i.val = 0 then (ts 0).subst σ else (ts 1).subst σ :=
        funext fun i => by fin_cases i <;> rfl
      simp only [Term.subst,e]
      exact congrArg₂ (· * ·) (ih 0) (ih 1)


theorem holdsMem (t : Tm) (i : Nat) : w.holds (.mem t i) ↔ M w i (w.val t) := by
  have h (s r : Tm) (e : w.val s = w.val r) : w.holds (.mem s i) → w.holds (.mem r i) :=
    w.elim₂ (a := .mem s i) (p := .equal s r)
      ⟨.replace 0 (.mem (v 0) i) s r _ _ (by simp [Formula.inst,Formula.subst,v,Term.subst,FOL.single,Formula.Alpha])
        (by simp [Formula.inst,Formula.subst,v,Term.subst,FOL.single,Formula.Alpha])⟩ ((w.eq ..).mpr e)
  exact ⟨h _ _ (vr ..).symm,h _ _ (vr ..)⟩

theorem holdsSet (i j : Nat) : w.holds (.setEq i j) ↔ obj w i = obj w j := by
  constructor
  · intro e
    apply Subtype.ext
    ext x
    let t := rep w x
    change w.holds (.mem t i) ↔ w.holds (.mem t j)
    have h (a : Formula) := w.elim₂ (p := .setEq i j) (a := a.instSet 0 i)
      (b := a.instSet 0 j) ⟨.replaceSet 0 a i j _ _ rfl rfl⟩ e
    have l := h (.mem t 0)
    have r := h (Formula.mem t 0).neg
    simp only [Formula.instSet,Formula.subst,tid,update_self,w.neg] at l r
    exact ⟨l,of_not_not ∘ mt r ∘ not_not.mpr⟩
  · intro e
    have d : Derives RCA0 ((Formula.all 0 (.iff (.mem (v 0) 0) (.mem (v 0) 1))) ⇒ₒ .setEq 0 1) :=
      RMLogic.specializeClosure ⟨.premise extensionality (Or.inl (Or.inl (Or.inr rfl)))⟩
    have h := w.sound (RMLogic.parameters v (fun u => if u = 0 then i else j) d)
    have k : w.holds (.all 0 (.iff (.mem (v 0) i) (.mem (v 0) j))) := by
      rw [w.all]
      intro t
      simp [Formula.inst,Formula.iff,Formula.subst,Formula.conj,w.neg,w.imp,v,Term.subst,FOL.single,holdsMem]
      have eq : M w i (w.val t) ↔ M w j (w.val t) := by
        change w.val t ∈ (obj w i).val ↔ w.val t ∈ (obj w j).val
        rw [e]
      exact ⟨eq.mp,eq.mpr⟩
    simp [Formula.subst,Formula.binder,Formula.iff,Formula.conj,v,Term.subst,w.imp] at h
    exact h k


open private fresh from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicSemantics
/-- Truth lemma for simultaneous assignments of number terms and set names. -/
theorem truth (hw : Full w) (a : Formula) (σ : Nat → Tm) (τ : Nat → Nat) :
    w.holds (a.subst σ τ) ↔ a.Realize (setsOf w) (w.val ∘ σ) (obj w ∘ τ) := by
  induction a generalizing σ τ with
  | equal s t => simp only [Formula.subst,w.eq,valTm,Formula.Realize]
  | setEq i j => exact holdsSet w _ _
  | mem t i => rw [Formula.subst,holdsMem,valTm]; rfl
  | neg a ih => exact (w.neg _).trans (not_congr (ih ..))
  | imp a b ia ib => exact (w.imp ..).trans (imp_congr (ia ..) (ib ..))
  | all i a ih =>
    let s := (a.fv.erase i).biUnion fun j => (σ j).varFinset
    let k := Formula.binder i s
    let f := update σ i (v k)
    change w.holds (.all k (a.subst f τ)) ↔ ∀ x, a.Realize _ (update _ i x) _
    rw [w.all,w.onto.forall]
    refine forall_congr' fun t => ?_
    rw [← comp_update,← ih]
    refine (w.alpha (substComp a f τ (FOL.single k t) id)).trans (w.alpha ?_)
    apply substCongr _ _ _ _ _ _ rfl _ (by intros; rfl)
    intro j hj
    by_cases e : j = i
    · simp [f,e,v,Term.subst,FOL.single]
    have u : k ∉ (σ j).varFinset := fun h =>
      fresh i s (Finset.mem_biUnion.mpr ⟨_,Finset.mem_erase.mpr ⟨e,hj⟩,h⟩)
    simp only [f,update_of_ne e,idleTerm _ _ t u]
  | allSet i a ih =>
    let s := (a.fs.erase i).image τ
    let k := Formula.binder i s
    let g := update τ i k
    change w.holds (.allSet k (a.subst σ g)) ↔ ∀ x, a.Realize _ _ (update _ i x)
    rw [hw.sets,(ontoObj w).forall]
    refine forall_congr' fun t => ?_
    rw [← comp_update,← ih]
    refine (w.alpha (substComp a σ g Term.var (update id k t))).trans (w.alpha ?_)
    apply substCongr _ _ _ _ _ _ rfl (by intros; apply tid)
    intro j hj
    by_cases e : j = i
    · simp [g,e]
    have u : τ j ≠ k := fun h =>
      fresh i s (Finset.mem_image.mpr ⟨_,Finset.mem_erase.mpr ⟨e,hj⟩,h⟩)
    simp [g,e,u]

theorem valid (hw : Full w) {a} (d : D a) : Valid (setsOf w) a := by
  intro ρ η
  choose τ h using fun i => ontoObj w (η i)
  have e : w.val ∘ (rep w ∘ ρ) = ρ := funext fun i => vr ..
  rw [← show obj w ∘ τ = η from funext h,← e]
  exact (truth w hw ..).mp (hw.th (RMLogic.parameters _ _ d))

theorem proveClose (a : Formula) (h : ∀ w, Full w → Valid (setsOf w) a) : Proves Base (close a) := by
  apply fullProof
  intro W hw
  have r := (RMLogic.Semantics.validClose (setsOf W) a).mpr (h W hw)
  have k := (truth W hw (close a).val Term.var id).mpr (r ..)
  rwa [unchanged] at k


abbrev Sets := Nat → Obj w
local notation "𝓢" => setsOf w
variable (ρ : Env w) (η : Sets w)
theorem rc (p q : Formula) : (p.conj q).Realize 𝓢 ρ η ↔ p.Realize 𝓢 ρ η ∧ q.Realize 𝓢 ρ η := by
  simp [Formula.conj,Formula.Realize]
theorem ri (p q : Formula) : (p.iff q).Realize 𝓢 ρ η ↔ (p.Realize 𝓢 ρ η ↔ q.Realize 𝓢 ρ η) := by
  simp only [Formula.iff,rc,Formula.Realize,iff_iff_implies_and_implies]
theorem rx (i : Nat) (p : Formula) : (Formula.ex i p).Realize 𝓢 ρ η ↔
    ∃ x, p.Realize 𝓢 (update ρ i x) η := by simp [Formula.ex,Formula.Realize]
theorem rs (i : Nat) (p : Formula) : (Formula.exSet i p).Realize 𝓢 ρ η ↔
    ∃ x, p.Realize 𝓢 ρ (update η i x) := by simp [Formula.exSet,Formula.Realize]
@[simp] theorem rv (i : Nat) : (v i).realize ρ = ρ i := rfl
@[simp] theorem rp (s t : Tm) : (pair s t).realize ρ = pairN w (s.realize ρ) (t.realize ρ) := rfl

theorem separate (hw : Full w) (i : Nat) {p q : Formula} (hp : Analytic p) (hq : Analytic q)
    (h : ∀ x, p.Realize 𝓢 (update ρ i x) η → ¬ q.Realize 𝓢 (update ρ i x) η) :
    ∃ U : Obj w, ∀ x, (p.Realize 𝓢 (update ρ i x) η → x ∈ U.val) ∧
      (q.Realize 𝓢 (update ρ i x) η → x ∉ U.val) := by
  let u := RMRecords.fresh (p.fs ∪ q.fs)
  have hu : u ∉ p.fs ∪ q.fs := fun e => lt_irrefl u (freshGt _ _ e)
  simp only [Finset.mem_union,not_or] at hu
  have d : Proves Base (sepInstance i u p q) :=
    ⟨.premise _ (Or.inr ⟨i,u,p,q,hp,hq,hu.1,hu.2,rfl⟩)⟩
  unfold sepInstance at d
  have e := valid w hw (RMLogic.specializeClosure d) ρ η
  rw [Formula.Realize] at e
  obtain ⟨U,k⟩ := (rs ..).mp (e h)
  refine ⟨U,?_⟩
  simpa only [Formula.Realize,rc,RMLogic.Semantics.updateSet _ _ hu.1,
    RMLogic.Semantics.updateSet _ _ hu.2, Term.realize,update_self] using k

theorem collectA (hw : Full w) (i : Nat) {p : Formula} (hp : p.IsArithmetic) :
    ∃ U : Obj w, ∀ x, x ∈ U.val ↔ p.Realize 𝓢 (update ρ i x) η := by
  obtain ⟨U,k⟩ := separate w ρ η hw i (p := p) (q := p.neg)
    ⟨[],p,hp,rfl⟩ ⟨[],p.neg,hp,rfl⟩ (fun _ f g => g f)
  exact ⟨U,fun x => ⟨fun e => by by_contra r; exact (k x).2 r e,(k x).1⟩⟩

theorem comprehension : Expected.comprehension := by
  rintro _ ⟨i,u,p,hp,hu,rfl⟩
  apply fullProof
  intro W hw
  have l := (RMLogic.comprehend (setsOf W) p i u hu).mpr (fun r s => collectA W r s hw i hp)
  have k := (truth W hw (TwoSort.comprehension i u p).val Term.var id).mpr (l ..)
  rwa [unchanged] at k


def edge (R : Obj w) (b a : N) := pairN w b a ∈ R.val
def prior (R G : Obj w) (a n : N) :=
  n ∈ G.val ∧ ∃ b i, n = pairN w b i ∧ edge w R b a

def histTest : Formula := .conj (.mem (v 1) 0) (.ex 2 (.ex 3
  (.conj (.equal (v 1) (pair (v 2) (v 3))) (pairMem 1 (v 2) (v 0)))))

theorem evalHist : histTest.Realize 𝓢 ρ η ↔ prior w (η 1) (η 0) (ρ 0) (ρ 1) := by
  simp [histTest,rc,rx,Formula.Realize,pairMem,prior,edge]

variable (hw : Full w)
theorem hasHist (R G : Obj w) (a : N) (h : Full w) :
    ∃ U : Obj w, ∀ n, n ∈ U.val ↔ prior w R G a n := by
  obtain ⟨U,k⟩ := collectA w (fun _ => a) (update (fun _ => R) 0 G) h 1 (p := histTest)
    (by simp [histTest,Formula.IsArithmetic,Formula.conj,Formula.ex,pairMem])
  exact ⟨U,by simpa [evalHist] using k⟩

def hist (h : Full w) (R G : Obj w) (a : N) := (hasHist w R G a h).choose
theorem histSpec (h : Full w) (R G : Obj w) (a n : N) :
    n ∈ (hist w h R G a).val ↔ prior w R G a n := (hasHist w R G a h).choose_spec n

theorem subAr {a : Formula} (h : a.IsArithmetic) (σ : Nat → Tm) (τ : Nat → Nat) :
    (a.subst σ τ).IsArithmetic := by
  induction a generalizing σ τ <;> simp_all [Formula.IsArithmetic,Formula.subst]

def Ar (P : Env w → Sets w → Prop) :=
  ∃ p : Formula, p.IsArithmetic ∧ ∀ ρ η, p.Realize 𝓢 ρ η ↔ P ρ η

/-- Low indices are reserved for local tests. Set slots 0, 1 and 2 hold the
candidate, relation and field. Original parameters occupy the shifted slots. -/
def shiftS (η : Sets w) : Sets w := fun j => η (j+5)
def shiftN (ρ : Env w) : Env w := fun j => ρ (j+10)
def argS (h : Full w) (z : Nat) (a : N) (η : Sets w) :=
  update (shiftS w η) z (hist w h (η 1) (η 0) a)

theorem memAr (h : Full w) (z i j : Nat) (t : Tm) :
    Ar w fun r s => t.realize r ∈ (argS w h z (r i) s j).val := by
  by_cases e : j = z
  · let σ : Nat → Tm := fun k => if k = 0 then v i else t
    have ar : histTest.IsArithmetic := by simp [histTest,Formula.IsArithmetic,Formula.conj,Formula.ex,pairMem]
    refine ⟨_,subAr ar σ id,fun r s => ?_⟩
    rw [RMLogic.substitution,evalHist]
    simp [e,argS,histSpec,σ]
  · exact ⟨.mem t (j+5),trivial,fun r s => by simp [Formula.Realize,argS,e,shiftS]⟩

/-- Inline the history in an arithmetic matrix. The map σ renames number
variables. A new number binder avoids the stage i and the free images.
Set equality is reduced to pointwise equivalence of membership. -/
theorem compile (h : Full w) (z i : Nat) (a : Formula) (ha : a.IsArithmetic) (σ : Nat → Nat) :
    Ar w fun r s => a.Realize 𝓢 (r ∘ σ) (argS w h z (r i) s) := by
  induction a generalizing σ with
  | equal t u =>
    exact ⟨.equal (t.relabel σ) (u.relabel σ),trivial,fun r s => by simp [Formula.Realize]⟩
  | mem t j =>
    simpa only [Formula.Realize,Term.realize_relabel] using memAr w h z i j (t.relabel σ)
  | setEq j k =>
    obtain ⟨p,hp,ep⟩ := memAr w h z i j (v (i+1))
    obtain ⟨q,hq,eq⟩ := memAr w h z i k (v (i+1))
    refine ⟨.all (i+1) (.iff p q),⟨⟨hp,hq⟩,hq,hp⟩,fun r s => ?_⟩
    simp only [Formula.Realize,ri,ep,eq,rv,update_self,update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self i))]
    exact ⟨fun e => Subtype.ext (Set.ext e),fun e x => by rw [e]⟩
  | neg a ih =>
    obtain ⟨p,hp,e⟩ := ih ha σ
    exact ⟨p.neg,hp,fun r s => not_congr (e r s)⟩
  | imp a b ia ib =>
    obtain ⟨p,hp,e⟩ := ia ha.1 σ
    obtain ⟨q,hq,f⟩ := ib ha.2 σ
    exact ⟨p.imp q,⟨hp,hq⟩,fun r s => imp_congr (e r s) (f r s)⟩
  | all x a ih =>
    let B := insert i (a.fv.image σ)
    let k := RMRecords.fresh B
    have hk : k ∉ B := fun e => lt_irrefl k (freshGt _ _ e)
    have ne : i ≠ k := fun e => hk (e ▸ Finset.mem_insert_self ..)
    obtain ⟨p,hp,e⟩ := ih ha (update σ x k)
    refine ⟨.all k p,hp,fun r s => ?_⟩
    simp only [Formula.Realize,e,update_of_ne ne]
    refine forall_congr' fun y => RMLogic.Semantics.dep _ a ?_ (by intros; rfl)
    intro j hj
    have nj : σ j ≠ k := fun t => hk (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,hj,t⟩))
    by_cases g : j = x <;> simp [g,nj]
  | allSet => exact False.elim ha


@[simp] theorem shiftNu (r : Env w) (i : Nat) (x : N) (h : i < 10) :
    shiftN w (update r i x) = shiftN w r := by
  funext j
  exact update_of_ne (by omega : j+10 ≠ i) _ _
@[simp] theorem shiftSu (s : Sets w) (i : Nat) (x : Obj w) (h : i < 5) :
    shiftS w (update s i x) = shiftS w s := by
  funext j
  exact update_of_ne (by omega : j+5 ≠ i) _ _

structure Rule where
  a : Nat
  m : Nat
  z : Nat
  body : Formula
  ar : body.IsArithmetic

def act (d : Rule) (r : Env w) (s : Sets w) (x y : N) (Z : Obj w) :=
  d.body.Realize 𝓢 (update (update r d.a x) d.m y) (update s d.z Z)

def nextBit (h : Full w) (d : Rule) (r : Env w) (s : Sets w) (R G : Obj w) (x y : N) :=
  act w d r s x y (hist w h R G x)

theorem bitAr (h : Full w) (d : Rule) (i j : Nat) :
    Ar w fun r s => nextBit w h d (shiftN w r) (shiftS w s) (s 1) (s 0) (r i) (r j) := by
  let σ := update (update (fun k : Nat => k+10) d.a i) d.m j
  have e (r : Env w) : r ∘ σ = update (update (shiftN w r) d.a (r i)) d.m (r j) := by
    simp only [σ,comp_update]; rfl
  simpa only [e,argS,nextBit,act] using compile w h d.z i d.body d.ar σ

def good (h : Full w) (d : Rule) (r : Env w) (s : Sets w) (R G : Obj w) (x : N) :=
  ∀ y, edge w G x y ↔ nextBit w h d r s R G x y

theorem goodAr (h : Full w) (d : Rule) :
    Ar w fun r s => good w h d (shiftN w r) (shiftS w s) (s 1) (s 0) (r 2) := by
  obtain ⟨p,hp,e⟩ := bitAr w h d 2 3
  refine ⟨.all 3 (.iff (pairMem 0 (v 2) (v 3)) p),⟨⟨trivial,hp⟩,hp,trivial⟩,fun r s => ?_⟩
  simp [Formula.Realize,ri,e,pairMem,edge,good]

def upto (R : Obj w) (b a : N) := b = a ∨ edge w R b a
def through (h : Full w) (d : Rule) (r : Env w) (s : Sets w) (R G : Obj w) (a : N) :=
  (∀ n, n ∈ G.val → ∃ b i, n = pairN w b i ∧ upto w R b a) ∧
  ∀ b, upto w R b a → good w h d r s R G b

def seg : Formula := .disj (.equal (v 2) (v 1)) (pairMem 1 (v 2) (v 1))
theorem segE : seg.Realize 𝓢 ρ η ↔ upto w (η 1) (ρ 2) (ρ 1) := by
  simp [seg,Formula.disj,Formula.Realize,pairMem,upto,edge,imp_iff_not_or]
theorem throughAr (h : Full w) (d : Rule) :
    Ar w fun r s => through w h d (shiftN w r) (shiftS w s) (s 1) (s 0) (r 1) := by
  obtain ⟨p,hp,e⟩ := goodAr w h d
  refine ⟨.conj (.all 5 (.imp (.mem (v 5) 0) (.ex 2 (.ex 3
    (.conj (.equal (v 5) (pair (v 2) (v 3))) seg))))) (.all 2 (.imp seg p)),
    ⟨⟨trivial,trivial,show seg.IsArithmetic from ⟨trivial,trivial⟩⟩,⟨trivial,trivial⟩,hp⟩,fun r s => ?_⟩
  simp [Formula.Realize,rc,rx,segE,e,through]

def claim (h : Full w) (d : Rule) (r : Env w) (s : Sets w) (F R : Obj w)
    (pos : Bool) (n : N) :=
  ∃ (G : Obj w) (a m : N), n = pairN w a m ∧ a ∈ F.val ∧ through w h d r s R G a ∧
    (if pos then edge w G a m else ¬ edge w G a m)

theorem claimAnalytic (h : Full w) (d : Rule) (pos : Bool) :
    ∃ p, Analytic p ∧ ∀ (r : Env w) (s : Sets w), p.Realize 𝓢 r s ↔
      claim w h d (shiftN w r) (shiftS w s) (s 2) (s 1) pos (r 0) := by
  obtain ⟨p,hp,e⟩ := throughAr w h d
  let b := pairMem 0 (v 1) (v 4)
  let q := Formula.ex 1 (.ex 4 (.conj (.equal (v 0) (pair (v 1) (v 4)))
    (.conj (.mem (v 1) 2) (.conj p (if pos then b else b.neg)))))
  have ar : q.IsArithmetic := by
    cases pos <;> simp [q,b,pairMem,Formula.ex,Formula.conj,Formula.IsArithmetic,hp]
  refine ⟨.exSet 0 q,⟨[0],q,ar,rfl⟩,fun r s => ?_⟩
  cases pos <;> simp [q,b,rs,rx,rc,Formula.Realize,e,pairMem,claim,edge]


structure Ordered (F R : Obj w) : Prop where
  field : ∀ {b a}, edge w R b a → b ∈ F.val
  irrefl : ∀ a, ¬ edge w R a a
  trans : ∀ {a b c}, edge w R a b → edge w R b c → edge w R a c
  least : ∀ U : Obj w, (∀ x, x ∈ U.val → x ∈ F.val) → (∃ x, x ∈ U.val) →
    ∃ a, a ∈ U.val ∧ ∀ b, b ∈ U.val → ¬ edge w R b a

open RMTrees (linearOrder wellOrder descending totalGraph)
theorem ordered (h : Full w) (f r : Nat)
    (l : (wellOrder f r).Realize 𝓢 ρ η) : Ordered w (η f) (η r) := by
  let s := update (update η 0 (η f)) 1 (η r)
  have l' : (wellOrder 0 1).Realize 𝓢 ρ s := by
    simpa [s,wellOrder,rc,rs,descending,totalGraph,functionOn,graphAt,pairMem,
      rx,Formula.Realize,show f ≠ max f r + 1 by omega,show r ≠ max f r + 1 by omega,
      show (linearOrder 0 1).Realize 𝓢 ρ s ↔ (linearOrder f r).Realize 𝓢 ρ η by
        simp [linearOrder,s,rc,rx,Formula.Realize,pairMem,Formula.disj]] using l
  have d : D (.imp (linearOrder 0 1)
      (.iff (wellOrder 0 1) (.allSet 3 (RMWellOrder.leastProperty 0 1 3)))) :=
    base RMWellOrder.equivalence
  have t := valid w h d ρ s
  rw [Formula.Realize,ri] at t
  have k := (t ((rc ..).mp l').1).mp l'
  have lin := ((rc ..).mp l).1
  simp only [linearOrder,rc,rx,Formula.Realize,rv,pairMem,rp,update_self,
    update_of_ne (by decide : (0:Nat) ≠ 1),update_of_ne (by decide : (0:Nat) ≠ 2),
    update_of_ne (by decide : (1:Nat) ≠ 2)] at lin
  refine ⟨?_,lin.2.1,fun e g => lin.2.2.1 _ _ _ ⟨e,g⟩,?_⟩
  · intro b a e
    obtain ⟨x,y,u,g,_⟩ := lin.1 _ e
    exact (pInj w u).1.symm ▸ g
  · simp [RMWellOrder.leastProperty,Formula.Realize,rc,rx,s,pairMem] at k
    rintro U sub ⟨x,hx⟩
    exact k U.val U.property sub x hx

variable {F R : Obj w}
theorem pick (h : Full w) (o : Ordered w F R) (i : Nat) {P : N → Prop}
    (p : Formula) (hp : p.IsArithmetic)
    (e : ∀ x, p.Realize 𝓢 (update ρ i x) η ↔ P x)
    (sub : ∀ x, P x → x ∈ F.val) (ex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, edge w R y x → ¬ P y := by
  obtain ⟨U,u⟩ := collectA w ρ η h i hp
  have k := o.least U
  simp only [u,e] at k
  obtain ⟨x,m,b⟩ := k sub ex
  exact ⟨x,m,fun y l t => b y t l⟩

theorem sameHist (h : Full w) {G H : Obj w} {x : N}
    (e : ∀ y, edge w R y x → ∀ m, edge w G y m ↔ edge w H y m) :
    hist w h R G x = hist w h R H x := by
  apply Subtype.ext
  ext n
  rw [histSpec,histSpec,prior,prior]
  by_cases t : ∃ b i, n = pairN w b i ∧ edge w R b x
  · obtain ⟨b,i,rfl,l⟩ := t
    exact and_congr (e b l i) Iff.rfl
  simp only [t,and_false]

theorem unique (h : Full w) (o : Ordered w F R) (d : Rule) {a : N} (ha : a ∈ F.val)
    {G H : Obj w} (g : through w h d ρ η R G a) (k : through w h d ρ η R H a) :
    G = H := by
  let P := fun b => upto w R b a ∧ ¬ ∀ i, edge w G b i ↔ edge w H b i
  have no : ¬ ∃ b, P b := by
    intro ex
    let s := update (update (fun _ => R) 0 G) 3 H
    let p := Formula.conj seg (Formula.all 4 (.iff (pairMem 0 (v 2) (v 4))
      (pairMem 3 (v 2) (v 4)))).neg
    have ar : p.IsArithmetic := by
      simp [p,seg,Formula.disj,Formula.conj,Formula.iff,Formula.IsArithmetic,pairMem]
    obtain ⟨b,⟨u,n⟩,first⟩ := pick w (fun _ => a) s h o 2 (P := P) p ar
      (by simp [p,s,P,segE,rc,ri,Formula.Realize,pairMem,edge])
      (by rintro x ⟨rfl|l,_⟩; exact ha; exact o.field l) ex
    have e : hist w h R G b = hist w h R H b := by
      apply sameHist
      intro y l
      have v : upto w R y a := Or.inr (u.elim (fun eq => eq ▸ l) (o.trans l))
      exact Classical.byContradiction fun f => first y l ⟨v,f⟩
    apply n
    intro i
    rw [g.2 b u i,k.2 b u i,nextBit,nextBit,e]
  apply Subtype.ext
  ext n
  constructor
  · intro m
    obtain ⟨b,i,rfl,l⟩ := g.1 _ m
    exact (Classical.byContradiction (fun f => no ⟨b,l,f⟩) : ∀ j, edge w G b j ↔ edge w H b j) i |>.mp m
  · intro m
    obtain ⟨b,i,rfl,l⟩ := k.1 _ m
    exact (Classical.byContradiction (fun f => no ⟨b,l,f⟩) : ∀ j, edge w G b j ↔ edge w H b j) i |>.mpr m


def padN (r : Env w) : Env w := fun j => r (j-10)
def padS (s : Sets w) (G R F : Obj w) : Sets w :=
  update (update (update (fun j => s (j-5)) 0 G) 1 R) 2 F

@[simp] theorem unpadN : shiftN w (padN w ρ) = ρ := by funext i; simp [shiftN,padN]
@[simp] theorem unpadS (G R F : Obj w) : shiftS w (padS w η G R F) = η := by
  funext i
  simp [shiftS,padS,show i+5 ≠ 0 by omega,show i+5 ≠ 1 by omega,show i+5 ≠ 2 by omega]
@[simp] theorem pad0 (G R F : Obj w) : padS w η G R F 0 = G := by simp [padS]
@[simp] theorem pad1 (G R F : Obj w) : padS w η G R F 1 = R := by simp [padS]
@[simp] theorem pad2 (G R F : Obj w) : padS w η G R F 2 = F := by simp [padS]

def forces (h : Full w) (d : Rule) (r : Env w) (s : Sets w) (F R K : Obj w) :=
  ∀ a, a ∈ F.val → ∀ G, through w h d r s R G a → ∀ m, edge w K a m ↔ edge w G a m

theorem separator (h : Full w) (o : Ordered w F R) (d : Rule) :
    ∃ K, forces w h d ρ η F R K := by
  obtain ⟨p,hp,e⟩ := claimAnalytic w h d true
  obtain ⟨q,hq,f⟩ := claimAnalytic w h d false
  have t := separate w (padN w ρ) (padS w η F R F) h 0 hp hq
  simp only [e,f,shiftNu w _ 0 _ (by decide),unpadN,unpadS,pad2,pad1,update_self] at t
  have dis : ∀ n, claim w h d ρ η F R true n → ¬ claim w h d ρ η F R false n := by
    rintro n ⟨G,a,m,rfl,l,g,y⟩ ⟨H,b,i,v,_,k,z⟩
    obtain ⟨rfl,rfl⟩ := pInj w v
    obtain rfl := unique w ρ η h o d l g k
    exact z y
  obtain ⟨K,u⟩ := t dis
  refine ⟨K,fun a l G g m => ⟨fun x => ?_,fun y => (u _).1 ⟨G,a,m,rfl,l,g,y⟩⟩⟩
  by_contra y
  exact (u _).2 ⟨G,a,m,rfl,l,g,y⟩ x

def supported (F K : Obj w) := ∀ n, n ∈ K.val → ∃ a m, n = pairN w a m ∧ a ∈ F.val

theorem restrictSep (h : Full w) (o : Ordered w F R) (d : Rule) :
    ∃ H, supported w F H ∧ forces w h d ρ η F R H := by
  obtain ⟨K,k⟩ := separator w ρ η h o d
  let p := Formula.conj (.mem (v 0) 0) (.ex 1 (.ex 2
    (.conj (.equal (v 0) (pair (v 1) (v 2))) (.mem (v 1) 2))))
  obtain ⟨H,u⟩ := collectA w ρ (padS w η K R F) h 0 (p := p)
    (by simp [p,Formula.conj,Formula.ex,Formula.IsArithmetic])
  simp only [p,rc,rx,Formula.Realize,rv,rp,pad0,pad2,update_self,
    update_of_ne (by decide : (0:Nat) ≠ 1),update_of_ne (by decide : (0:Nat) ≠ 2),
    update_of_ne (by decide : (1:Nat) ≠ 2)] at u
  refine ⟨H,fun n e => ((u n).mp e).2,fun a l G g m => ?_⟩
  exact Iff.trans ⟨fun e => ((u _).mp e).1,fun e => (u _).mpr ⟨e,a,m,rfl,l⟩⟩ (k a l G g m)

/-- Insert the new column and discard every later column, including noncodes. -/
theorem adjoin (h : Full w) (d : Rule) (R H : Obj w) (a : N) :
    ∃ G : Obj w, ∀ n, n ∈ G.val ↔ prior w R H a n ∨
      ∃ m, n = pairN w a m ∧ nextBit w h d ρ η R H a m := by
  obtain ⟨p,hp,e⟩ := bitAr w h d 0 3
  let q := histTest.disj (.ex 3 (.conj (.equal (v 1) (pair (v 0) (v 3))) p))
  have ar : q.IsArithmetic := by
    simp [q,histTest,Formula.IsArithmetic,Formula.disj,Formula.ex,Formula.conj,pairMem,hp]
  obtain ⟨G,u⟩ := collectA w (update (padN w ρ) 0 a) (padS w η H R H) h 1 ar
  refine ⟨G,?_⟩
  simpa [q,Formula.disj,Formula.Realize,evalHist,rx,rc,e,imp_iff_not_or] using u


theorem extendAt (h : Full w) (o : Ordered w F R) (d : Rule) (H : Obj w) (a : N)
    (earlier : ∀ b, edge w R b a → good w h d ρ η R H b) :
    ∃ G, through w h d ρ η R G a ∧
      ∀ m, edge w G a m ↔ nextBit w h d ρ η R H a m := by
  obtain ⟨G,u⟩ := adjoin w ρ η h d R H a
  have old (b : N) (l : edge w R b a) (m : N) : edge w G b m ↔ edge w H b m := by
    refine ⟨fun g => ?_,fun y => (u _).mpr (Or.inl ⟨y,b,m,rfl,l⟩)⟩
    rcases (u _).mp g with r|⟨i,e,_⟩
    · exact r.1
    exact (o.irrefl a ((pInj w e).1 ▸ l)).elim
  have now (m : N) : edge w G a m ↔ nextBit w h d ρ η R H a m := by
    refine ⟨fun g => ?_,fun y => (u _).mpr (Or.inr ⟨m,rfl,y⟩)⟩
    rcases (u _).mp g with ⟨_,b,i,e,l⟩|⟨i,e,t⟩
    · exact (o.irrefl a ((pInj w e).1.symm ▸ l)).elim
    exact (pInj w e).2.symm ▸ t
  refine ⟨G,⟨?_,?_⟩,now⟩
  · intro n y
    rcases (u n).mp y with ⟨_,b,i,e,l⟩|⟨i,e,_⟩
    · exact ⟨b,i,e,Or.inr l⟩
    exact ⟨a,i,e,Or.inl rfl⟩
  · rintro b l m
    have eq : hist w h R G b = hist w h R H b := by
      apply sameHist
      intro c k
      exact old c (l.elim (fun t => t ▸ k) (o.trans k))
    rw [nextBit,eq]
    rcases l with rfl|lt
    · exact now m
    exact (old b lt m).trans (earlier b lt m)

/-- Minimize the arithmetic failure predicate for the fixed separator H.
The assumption about earlier columns is only that their equations hold. -/
theorem solve (h : Full w) (o : Ordered w F R) (d : Rule) :
    ∃ H, supported w F H ∧ ∀ a, a ∈ F.val → good w h d ρ η R H a := by
  obtain ⟨H,s,k⟩ := restrictSep w ρ η h o d
  refine ⟨H,s,fun b l => ?_⟩
  by_contra bad
  obtain ⟨p,hp,e⟩ := goodAr w h d
  let P := fun a => a ∈ F.val ∧ ¬ good w h d ρ η R H a
  obtain ⟨a,⟨m,n⟩,first⟩ := pick w (padN w ρ) (padS w η H R F) h o 2 (P := P)
    (.conj (.mem (v 2) 2) p.neg) ⟨trivial,hp⟩
    (by simp [P,rc,Formula.Realize,e]) (fun _ t => t.1) ⟨b,l,bad⟩
  obtain ⟨G,g,y⟩ := extendAt w ρ η h o d H a
    (fun x t => Classical.byContradiction fun r => first x t ⟨o.field t,r⟩)
  exact n fun i => (k a m G g i).trans (y i)

theorem historyE (r g z a : Nat) :
    (RMTrees.history r g z a).Realize 𝓢 ρ η ↔
      ∀ n, n ∈ (η z).val ↔ prior w (η r) (η g) (ρ a) n := by
  simp [RMTrees.history,Formula.Realize,ri,rc,rx,pairMem,prior,edge,
    show a ≠ a+1 by omega,show a ≠ a+2 by omega,show a ≠ a+3 by omega,
    show a+1 ≠ a+2 by omega,show a+1 ≠ a+3 by omega,show a+2 ≠ a+3 by omega]

theorem supportE (f g : Nat) :
    (RMTrees.supportedOn f g).Realize 𝓢 ρ η ↔ supported w (η f) (η g) := by
  simp [RMTrees.supportedOn,Formula.Realize,rc,rx,supported]

/-- Recover the original named instance, with its exact history test on all
numbers. Freshness removes the solution name from the parameters of θ. -/
theorem recursion : Expected.recursion := by
  rintro _ ⟨a,m,z,p,ne,ar,rfl⟩
  unfold RMTrees.atrInstance
  apply proveClose
  intro W h r s
  let f := RMRecords.fresh (insert z p.fs)
  have big (i) (hi : i ∈ insert z p.fs) : i < f := freshGt _ _ hi
  have bz := big z (by simp)
  have ez : f + 2 ≠ z := by omega
  have rz : f + 1 ≠ z := by omega
  have no : f+2 ∉ p.fs := by
    intro t
    have := big _ (Finset.mem_insert_of_mem t)
    omega
  have nf : f ≠ f+2 := by omega
  have rf : f+1 ≠ f+2 := by omega
  dsimp [f] at ez rz nf rf no
  let d : Rule := ⟨a,m,z,p,ar⟩
  rw [Formula.Realize]
  intro wo
  obtain ⟨H,sup,eq⟩ := solve W r s h (ordered W r s h f (f+1) wo) d
  apply (rs ..).mpr
  refine ⟨H,(rc ..).mpr ⟨?_,?_⟩⟩
  · rw [supportE]
    simpa [f] using sup
  rw [Formula.Realize]
  intro x
  rw [Formula.Realize,Formula.Realize,rs]
  simp only [rv,update_self,update_of_ne nf]
  intro hx
  let Z := hist W h (s (f+1)) H x
  refine ⟨Z,(rc ..).mpr ⟨?_,?_⟩⟩
  · rw [historyE]
    simpa only [update_self,update_of_ne rz,update_of_ne ez,update_of_ne rf] using histSpec W h (s (f+1)) H x
  rw [Formula.Realize]
  intro y
  rw [ri]
  have k := eq x hx y
  simp only [column,pairMem,Formula.Realize,rp,rv,update_self,update_of_ne ne,update_of_ne ez]
  rw [update_comm ez,RMLogic.Semantics.updateSet _ _ no]
  exact k

end
end PC2D1.FND05.RMSepToATR
