import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BadDescent
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.TreeCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ACA
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.BadDescent
open PABase FiniteRecords CantorCompare TwoSort Function FirstOrder Graph
open private unclose generalizeAll
  eliminate from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ACA
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section

namespace Bridge
inductive Rel : Nat → Type where
  | pred (i : Nat) : Rel 1
abbrev L : Language := ⟨Arithmetic.Op, Rel⟩
abbrev H := HilbertSyntax.Formula L
abbrev W := FOL.Term L

def dn : W → T
  | .var x => .var x
  | .func f ts => .func f fun i => dn (ts i)
def up : T → W
  | .var x => .var x
  | .func f ts => .func f fun i => up (ts i)
@[simp] theorem du (t : T) : dn (up t) = t := by
  induction t <;> simp [dn,up, *]
@[simp] theorem vars (t : W) : (dn t).varFinset = t.varFinset := by
  induction t <;> simp [dn, *]
theorem ds (t : W) (σ : Nat → W) :
    dn (t.subst σ) = (dn t).subst (dn ∘ σ) := by
  induction t <;> simp [dn, *]
theorem dr (t : W) (σ : Nat → Nat) :
    dn (t.relabel σ) = (dn t).relabel σ := by
  induction t <;> simp [dn, *]

def down : H → Formula
  | .atom (.pred u) ts => .mem (dn (ts 0)) u
  | .equal s t => .equal (dn s) (dn t)
  | .neg a => (down a).neg
  | .imp a b => (down a).imp (down b)
  | .all x a => .all x (down a)
def liftF : Formula → H
  | .mem t u => .atom (.pred u) fun _ => up t
  | .equal s t => .equal (up s) (up t)
  | .neg a => (liftF a).neg
  | .imp a b => (liftF a).imp (liftF b)
  | .all x a => .all x (liftF a)
  | _ => .equal (.var 0) (.var 0)
def Plain (a : Formula) := down (liftF a) = a
open HilbertSyntax.Formula (toFOL)
theorem fv (a : H) : (down a).fv = a.toFOL.fv := by
  induction a with
  | atom r ts => cases r; simp [down,Formula.fv,toFOL,FOL.Formula.fv]
  | _ => simp [down,Formula.fv,toFOL,FOL.Formula.fv,FOL.Formula.neg, *]

theorem sub (a : H) (σ : Nat → W) :
    down (a.subst σ) = (down a).subst (dn ∘ σ) id := by
  induction a generalizing σ with
  | atom r ts => cases r; simp [down,HilbertSyntax.Formula.subst,Formula.subst,ds]
  | all x a ih =>
    have h : a.toFOL.binderName x σ = Formula.binder x
        (((down a).fv.erase x).biUnion fun i => (dn (σ i)).varFinset) := by
      simp only [vars,fv,FOL.Formula.binderName,Formula.binder]
    simp only [HilbertSyntax.Formula.subst,down,Formula.subst,ih,h,comp_apply]
    congr 2
    funext i
    by_cases hi : i = x <;> simp [hi,dn]
  | _ => simp [down,HilbertSyntax.Formula.subst,Formula.subst,ds, *]

def code : H → List Nat → H
  | .atom r ts, l => .atom r fun i => (ts i).relabel (FOL.Formula.leafCode l)
  | .equal s t, l => .equal (s.relabel (FOL.Formula.leafCode l)) (t.relabel (FOL.Formula.leafCode l))
  | .neg a, l => (code a l).neg
  | .imp a b, l => (code a l).imp (code b l)
  | .all x a, l => .all 0 (code a (x::l))
theorem codeF (a : H) (l : List Nat) : (code a l).toFOL = a.toFOL.alphaCode l := by
  induction a generalizing l <;> simp [code,toFOL,FOL.Formula.alphaCode,FOL.Formula.neg, *]
def decoded : H → Formula
  | .atom (.pred u) ts => .mem (dn (ts 0)) (2*u)
  | .equal s t => .equal (dn s) (dn t)
  | .neg a => (decoded a).neg
  | .imp a b => (decoded a).imp (decoded b)
  | .all x a => .all x (decoded a)
theorem codeD (a : H) (l : List Nat) : decoded (code a l) = (down a).alphaCode l [] := by
  induction a generalizing l with
  | atom r ts => cases r; simp [code,decoded,down,Formula.alphaCode,dr,FOL.Formula.leafCode]
  | _ => simp [code,decoded,down,Formula.alphaCode,dr, *]

theorem instAlpha {a b : H} {x : Nat} {t : W} (h : (a.inst x t).Alpha b) :
    ((down a).inst x (dn t)).Alpha (down b) := by
  have e : code (a.inst x t) [] = code b [] := by
    rw [← Hilbert.expandLocal (code _ _), ← Hilbert.expandLocal (code b []),codeF,codeF]
    exact congrArg HilbertSyntax.Formula.expand h
  have k : dn ∘ FOL.single x t = FOL.single x (dn t) := by
    funext i
    by_cases hi : i = x <;> simp [hi,FOL.single,dn]
  have q := congrArg decoded e
  rw [codeD,codeD,HilbertSyntax.Formula.inst,sub,k] at q
  exact q

def theory : HilbertSyntax.Theory L := {s | Derives ACA (down s.val)}

theorem translate {a : H} (p : HilbertSyntax.Derives theory a) : Derives ACA (down a) := by
  obtain ⟨p⟩ := p
  induction p with
  | premise s h => exact h
  | taut p f h =>
    have eq : down (p.fill f) = TwoSort.fill p (down ∘ f) := by
      clear h
      induction p <;> simp [HilbertSyntax.Pattern.fill,down,TwoSort.fill, *]
    rw [eq]
    exact ⟨.taut _ _ h⟩
  | inst x a t b h => exact ⟨.inst x (down a) (dn t) _ (instAlpha h)⟩
  | dist x a b h => exact ⟨.dist x (down a) (down b) (by rw [fv]; exact h)⟩
  | refl t => exact ⟨.refl (dn t)⟩
  | replace x a s t b c h k => exact ⟨.replace x (down a) (dn s) (dn t) _ _ (instAlpha h) (instAlpha k)⟩
  | mp _ _ ih ik => exact ⟨.mp ih.some ik.some⟩
  | gen x _ ih => exact ⟨.gen x ih.some⟩


def Simple : Formula → Prop
  | .equal .. | .mem .. => True
  | .neg a | .all _ a => Simple a
  | .imp a b => Simple a ∧ Simple b
  | _ => False

theorem plain {a : Formula} (h : Simple a) : down (liftF a) = a := by
  induction a <;> simp_all [Simple,down,liftF]
theorem ar {a : Formula} (h : Simple a) : a.IsArithmetic := by
  induction a <;> simp_all [Simple,Formula.IsArithmetic]
theorem simpleSub {a : Formula} (h : Simple a) (σ : Nat → T) :
    Simple (a.subst σ id) := by
  induction a generalizing σ <;> simp_all [Simple,Formula.subst]
@[simp] theorem simpleOf (a : F) : Simple (ofArithmetic a) := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [Simple,ofArithmetic, *]
@[simp] theorem fsOf (a : F) : (ofArithmetic a).fs = ∅ := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [Formula.fs,ofArithmetic, *]

def sentence (a : H) : HilbertSyntax.Sentence L :=
  ⟨(a.fv.sort (· ≤ ·)).foldr HilbertSyntax.Formula.all a, by
    have e (l : List Nat) (i : Nat) :
        i ∈ (l.foldr HilbertSyntax.Formula.all a).fv ↔ i ∈ a.fv ∧ i ∉ l := by
      induction l with
      | nil => simp
      | cons x l ih =>
        change i ∈ (l.foldr HilbertSyntax.Formula.all a).fv.erase x ↔ _
        simp [ih]; grind
    ext i
    simp [e]⟩

theorem block (a : H) (l : List Nat) :
    Derives ACA (down (l.foldr HilbertSyntax.Formula.all a)) ↔ Derives ACA (down a) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [← ih,List.foldr_cons,down]
    constructor
    · rintro ⟨p⟩
      exact ⟨.mp (.inst x _ (.var x) _ (by simp [Formula.inst,FOL.single,Formula.subst_id,Formula.Alpha])) p⟩
    · exact fun p => ⟨.gen x p.some⟩

abbrev Env (M : Type) := Nat → (Set.univ : Set (Set M))
abbrev holds {M : Type} [(Arithmetic.lang []).Structure M] [Nonempty M]
    (η : Env M) (ρ : Nat → M) (a : Formula) :=
  a.Realize Set.univ ρ η

section
variable {M : Type} [st : L.Structure M] [Nonempty M]
abbrev reduct : (Arithmetic.lang []).Structure M where
  funMap := st.funMap
  RelMap := fun r => Fin.elim0 r.val
def env : Env M := fun i => ⟨{x | st.RelMap (Rel.pred i) (fun _ => x)},Set.mem_univ _⟩
attribute [local instance] reduct

theorem realizeDn (ρ : Nat → M) (t : W) : (dn t).realize ρ = t.realize ρ := by
  induction t with
  | var => rfl
  | func f ts ih => simp only [dn,Language.Term.realize_func,ih]; rfl

theorem realizeDown (a : H) (ρ : Nat → M) :
    holds env ρ (down a) ↔ a.toFOL.Realize ρ := by
  induction a generalizing ρ with
  | atom r ts =>
    cases r
    simp only [holds,down,Formula.Realize,realizeDn,toFOL,FOL.Formula.Realize]
    apply iff_of_eq
    apply congrArg (st.RelMap _)
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  | _ => simp_all [holds,down,Formula.Realize,realizeDn,toFOL,FOL.Formula.Realize,FOL.Formula.neg]

theorem closed (a : H) :
    (∀ ρ : Nat → M, (sentence a).val.toFOL.Realize ρ) ↔
    ∀ ρ : Nat → M, holds env ρ (down a) := by
  simp only [realizeDown,sentence]
  generalize a.fv.sort (· ≤ ·) = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [← ih]
    exact ⟨fun h ρ => by
      have q := h ρ
      simp only [List.foldr_cons,toFOL,FOL.Formula.Realize] at q
      simpa using q (ρ x),fun h _ _ => h _⟩

def Validated {N : Type} [(Arithmetic.lang []).Structure N] [Nonempty N] (η : Env N) :=
  ∀ a, Simple a → Derives ACA a → ∀ ρ, holds η ρ a

theorem model (h : Hilbert.Models theory M) : Validated (env (M := M)) := by
  intro a ha p
  rw [← plain ha]
  apply (closed _).mp
  apply h
  change Derives ACA (down (((liftF a).fv.sort (· ≤ ·)).foldr HilbertSyntax.Formula.all (liftF a)))
  rw [block,plain ha]
  exact p
end

theorem derive (a : Formula) (ha : Simple a)
    (h : ∀ (M : Type) [(Arithmetic.lang []).Structure M] [Nonempty M] (η : Env M),
      Validated η → ∀ ρ, holds η ρ a) : Derives ACA a := by
  rw [← plain ha, ← block _ ((liftF a).fv.sort (· ≤ ·))]
  apply translate
  apply (Hilbert.complete theory (sentence (liftF a))).mpr
  intro M st ne hm
  letI := reduct (M := M)
  apply (closed _).mpr
  rw [plain ha]
  exact h M env (model hm)


section
variable {M : Type} [(Arithmetic.lang []).Structure M] [Nonempty M]
  (η : Env M) (ρ : Nat → M) (a b : Formula) (x : Nat)

theorem hImp : holds η ρ (.imp a b) ↔ (holds η ρ a → holds η ρ b) := by rfl
theorem hNeg : holds η ρ (.neg a) ↔ ¬ holds η ρ a := by rfl
theorem hAll : holds η ρ (.all x a) ↔ ∀ t, holds η (update ρ x t) a := by rfl
theorem hEq (s t : T) : holds η ρ (.equal s t) ↔ s.realize ρ = t.realize ρ := by rfl
theorem hMem (t : T) : holds η ρ (.mem t x) ↔ t.realize ρ ∈ (η x).val := by rfl
theorem hAnd : holds η ρ (.conj a b) ↔ holds η ρ a ∧ holds η ρ b := by
  simp [Formula.conj,hNeg,hImp]
theorem hOr : holds η ρ (.disj a b) ↔ holds η ρ a ∨ holds η ρ b := by
  simp [Formula.disj,hNeg,hImp,imp_iff_not_or]
theorem hEx : holds η ρ (.ex x a) ↔ ∃ t, holds η (update ρ x t) a := by
  simp [Formula.ex,hNeg,hAll]
theorem hIff : holds η ρ (.iff a b) ↔ (holds η ρ a ↔ holds η ρ b) := by
  rw [Formula.iff,hAnd,hImp,hImp]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem hInst (t : T) : holds η ρ (a.inst x t) ↔ holds η (update ρ x (t.realize ρ)) a :=
  Formula.satInst _ (a := a) (x := x) (t := t) rfl ρ η
theorem hAr (f : F) : holds η ρ (ofArithmetic f) ↔ sat ρ f := by
  induction f generalizing ρ with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [ofArithmetic,hImp,hNeg,hAll,hEq,eqn,impn,negn,alln, *]

variable {η}
theorem induction (h : Validated η) (ha : Simple a) (p : M → Prop)
    (e : ∀ m, holds η (update ρ x m) a ↔ p m)
    (base : p Z) (next : ∀ m, p m → p (S m)) : ∀ m, p m := by
  have q := h (inductionFormula x a)
    (by simp [inductionFormula,Formula.conj,Simple,ha,Formula.inst,simpleSub ha])
    ⟨unclose _ (InductionProof.inductionTree x a (ar ha))⟩ ρ
  simp only [inductionFormula,hImp,hAnd,hAll,hInst,ez,es,Language.Term.realize_var,
    update_self,update_idem,e] at q
  exact q ⟨base,next⟩

theorem pa (h : Validated η) : Hilbert.Models Arithmetic.PA M := by
  intro s hs
  rcases hs with hs | ⟨x,f,_,rfl⟩
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    apply (closure f).mpr
    intro r
    apply (hAr η r f).mp
    exact h _ (simpleOf _) ⟨unclose _ (.premise _
      (.inl (.inl (List.mem_map.mpr ⟨f,hf,rfl⟩))))⟩ r
  · apply (scheme x f).mpr
    intro r
    exact induction r _ x h (simpleOf f) _ (fun _ => hAr _ _ _)
end
end Bridge
open Bridge TreeCodes
attribute [local simp] hImp hNeg hAll hEq hMem hAnd hOr hEx hIff hAr ez es ev ltn


variable {N : Model} {η : Env N} {a c l g d e : F}
open PARecCodes (get push)
local notation "s₀" => Arithmetic.succ
local notation "z₀" => Arithmetic.zero
local infixr:30 " ⟹ " => Formula.imp
local infixr:35 " ⋏ " => Formula.conj

def Least (p : N → Prop) (x : N) := p x ∧ ∀ y, R y x → ¬ p y
theorem leastUnique {p : N → Prop} {x y : N} (u : Least p x) (w : Least p y) : x = y := by
  rcases tri x y with h|h|h
  · exact (w.2 _ h u.1).elim
  · exact h
  · exact (u.2 _ h w.1).elim

theorem leastExists (h : Validated η) (f : Formula) (hf : Simple f) (ρ : Nat → N)
    (p : N → Prop) (eq : ∀ m n, holds η (update (update ρ 1 m) 0 n) f ↔ p n)
    (w : ∃ x, p x) : ∃ x, Least p x := by
  by_contra hn
  have none : ∀ m : N, ∀ n, R n m → ¬ p n := by
    refine Bridge.induction ρ (.all 0 (lt (v 0) (v 1) ⟹ f.neg)) 1 h
      (by simp [Simple,lt,hf]) _ ?_ ?_ ?_
    · intro m; simp [lt,eq]
    · exact fun n k => (excl k (botD n)).elim
    intro m ih n k pn
    rcases splitD (succD.mp k) with u|rfl
    · exact ih n u pn
    exact hn ⟨_,pn,ih⟩
  obtain ⟨x,hx⟩ := w
  exact none (S x) x (reflD _) hx

def Miss (η : Env N) (x : N) := OK x ∧ x ∉ (η 0).val
def Low (η : Env N) (x y : N) := Miss η y ∧ LTc y x
def Next (η : Env N) (x y : N) :=
  (Miss η x ∧ Least (Low η x) y) ∨ ¬ Miss η x ∧ y = Z
def Fails (η : Env N) := (∀ x, Miss η x → ∃ y, Low η x y) ∧ ∃ x, Miss η x
def Run (η : Env N) (k r : N) :=
  S k = fst r ∧ Least (Miss η) (get r Z) ∧
    ∀ i, R i k → Next η (get r i) (get r (S i))
def At (η : Env N) (i x : N) := pk i x ∈ (η 1).val

structure Codes (a c l g : F) : Prop where
  ha : U (fun _ => check) a
  hc : V (@cmp) c
  hl : U (@fst) l
  hg : V (@get) g

variable (C : Codes a c l g)
include C
theorem failSat (ρ : Nat → N) : holds η ρ (failure a c) ↔ Fails η := by
  simp [failure,missing,lower,yes,before,C.ha N,C.hc N,Fails,Miss,Low,OK,LTc]

theorem firstExists (h : Validated η) (w : Fails η) : ∃ x, Least (Miss η) x := by
  refine leastExists h (missing a (v 0)) (by simp [missing,Formula.conj,Simple])
    (fun _ => Z) _ ?_ w.2
  intro m n
  simp [missing,yes,C.ha N,Miss,OK]

theorem nextExists (h : Validated η) (w : Fails η) (x : N) : ∃ y, Next η x y := by
  by_cases hx : Miss η x
  · have t : ∃ y, Least (Low η x) y := by
      refine leastExists h (lower a c (v 2) (v 0))
        (by simp [lower,missing,Formula.conj,Simple]) (fun _ => x) _ ?_ (w.1 x hx)
      intro m n
      simp [lower,missing,yes,before,C.ha N,C.hc N,Miss,Low,OK,LTc]
    exact ⟨_,.inl ⟨hx,t.choose_spec⟩⟩
  exact ⟨_,.inr ⟨hx,rfl⟩⟩

theorem recordSat (ρ : Nat → N) (i j : Nat) (hi : i < 6) (hj : j < 6) :
    holds η ρ (record a c l g (v i) (v j)) ↔ Run η (ρ i) (ρ j) := by
  simp (disch := omega) [record,start,step,lower,missing,lt,yes,before,
    C.ha N,C.hc N,C.hl N,C.hg N,Run,Next,Least,Low,Miss,OK,LTc]


omit C in
theorem pushFacts (r x i : N) : S (fst r) = fst (push r x) ∧ x = get (push r x) (fst r) ∧
    (R i (fst r) → get r i = get (push r x) i) :=
  pushLaw (fst r) (numerator r) (increment r) x i

omit C in
theorem extendRun {k r x : N} (u : Run η k r) (w : Next η (get r k) x) :
    Run η (S k) (push r x) := by
  have hp (i : N) := pushFacts r x i
  simp only [← u.1] at hp
  have keep (i : N) (hi : D i k) := (hp i).2.2 (succD.mpr hi)
  refine ⟨(hp Z).1, by rw [← keep Z (botD _)]; exact u.2.1, ?_⟩
  intro i hi
  rw [← keep i (succD.mp hi)]
  rcases splitD (succD.mp hi) with h|rfl
  · rw [← keep (S i) h]
    exact u.2.2 i h
  rw [← (hp Z).2.1]
  exact w

omit C in
theorem simpleRecord (a c l g : F) (i j : T) : Simple (record a c l g i j) := by
  simp [record,start,step,lower,missing,lt,Formula.conj,Formula.disj,Formula.ex,Simple]

theorem records (h : Validated η) (w : Fails η) : ∀ k, ∃ r, Run η k r := by
  refine Bridge.induction (fun _ => Z) (.ex 1 (record a c l g (v 0) (v 1))) 0 h
    (by simp [Formula.ex,Simple,simpleRecord]) _ ?_ ?_ ?_
  · intro m; simp [recordSat C _ 0 1 (by decide) (by decide)]
  · obtain ⟨x,hx⟩ := firstExists C h w
    let r : N := FiniteRecords.mk Z Z Z
    have q := pushFacts r x Z
    rw [show fst r = Z by simp [r,FiniteRecords.mk] ] at q
    exact ⟨push r x,q.1,by rw [← q.2.1]; exact hx,fun i hi => (excl hi (botD i)).elim⟩
  rintro m ⟨r,u⟩
  obtain ⟨x,hx⟩ := nextExists C h w (get r m)
  exact ⟨_,extendRun u hx⟩

omit C in
theorem nextUnique {x y z : N} (u : Next η x y) (w : Next η x z) : y = z := by
  rcases u with ⟨hx,hy⟩|⟨hx,rfl⟩ <;> rcases w with ⟨hz,hw⟩|⟨hz,rfl⟩
  · exact leastUnique hy hw
  · contradiction
  · contradiction
  · rfl

theorem agree (h : Validated η) {k j r t : N} (u : Run η k r) (w : Run η j t) :
    ∀ i, D i k → D i j → get r i = get t i := by
  let ρ := fun n : Nat => if n = 1 then k else if n = 2 then j else if n = 3 then r else t
  refine Bridge.induction ρ
    (le (v 0) (v 1) ⟹ le (v 0) (v 2) ⟹ Formula.all 5 (
      ofArithmetic (at2 g (v 3) (v 0) (v 5)) ⟹ ofArithmetic (at2 g (v 4) (v 0) (v 5))))
    0 h (by simp [Simple,le]) _ ?_ (fun _ _ => leastUnique u.2.1 w.2.1) ?_
  · intro i; simp [le,len,C.hg N,ρ]
  intro i ih ik ij
  have e := u.2.2 i ik
  rw [ih (weakR ik) (weakR ij)] at e
  exact nextUnique e (w.2.2 i ij)

def GraphSpec (η : Env N) :=
  ∀ i x, At η i x ↔ ∃ r, Run η i r ∧ x = get r i

theorem graphSpec (ρ : Nat → N) (q : holds η ρ (graphEq a c l g)) : GraphSpec η := by
  simp [graphEq,graphBody,recordSat C _ 1 3 (by decide) (by decide),C.hg N] at q
  intro i x
  rw [At,q]
  constructor
  · rintro ⟨j,r,e,u⟩
    have h₁ : i = j := by simpa using congrArg (fst (N := N)) e
    have h₂ : x = get r j := by simpa using congrArg (snd (N := N)) e
    subst j
    exact ⟨r,u,h₂⟩
  · rintro ⟨r,u,h⟩
    exact ⟨i,r,by rw [h],u⟩

theorem functional (h : Validated η) (q : GraphSpec η)
    {i x y : N} (u : At η i x) (w : At η i y) : x = y := by
  obtain ⟨r,hr,rfl⟩ := (q _ _).mp u
  obtain ⟨t,ht,rfl⟩ := (q _ _).mp w
  exact agree C h hr ht i (reflD _) (reflD _)

theorem successor (h : Validated η) (q : GraphSpec η)
    {i x y : N} (u : At η i x) (w : At η (S i) y) : Next η x y := by
  obtain ⟨r,hr,rfl⟩ := (q _ _).mp u
  obtain ⟨t,ht,rfl⟩ := (q _ _).mp w
  rw [agree C h hr ht i (reflD _) (weakR (show R i (S i) from reflD _))]
  exact ht.2.2 i (reflD _)


theorem allEntries (h : Validated η) (w : Fails η) (q : GraphSpec η) (i : N) :
    ∃ x, At η i x := by
  obtain ⟨r,u⟩ := records C h w i
  exact ⟨_,(q _ _).mpr ⟨r,u,rfl⟩⟩

theorem allMissing (h : Validated η) (w : Fails η) (q : GraphSpec η) :
    ∀ i x, At η i x → Miss η x := by
  refine Bridge.induction (fun _ => Z) (.all 1 (entry (v 0) (v 1) ⟹ missing a (v 1)))
    0 h (by simp [Simple,entry,missing,Formula.conj]) _ ?_ ?_ ?_
  · intro i; simp [entry,At,missing,Miss,OK,yes,C.ha N]
  · intro x u
    obtain ⟨r,t,rfl⟩ := (q _ _).mp u
    exact t.2.1.1
  intro i ih y v
  obtain ⟨x,u⟩ := allEntries C h w q i
  rcases successor C h q u v with ⟨_,k⟩|⟨n,_⟩
  · exact k.1.1
  exact (n (ih x u)).elim

theorem descending (h : Validated η) (w : Fails η) (q : GraphSpec η)
    (i x : N) (u : At η i x) : ∀ j y, R i j → At η j y → LTc y x := by
  let ρ := fun n : Nat => if n = 2 then i else x
  refine Bridge.induction ρ (.all 1 (lt (v 2) (v 0) ⟹ entry (v 0) (v 1) ⟹
    ofArithmetic (before c (v 1) (v 3)))) 0 h
    (by simp [Simple,entry,lt]) _ ?_ (fun _ t => (excl t (botD _)).elim) ?_
  · intro j; simp [entry,At,lt,before,C.hc N,LTc,ρ]
  intro j ih y ij v
  obtain ⟨z,t⟩ := allEntries C h w q j
  have hz := allMissing C h w q j z t
  have yz : LTc y z := by
    rcases successor C h q t v with ⟨_,k⟩|⟨n,_⟩
    · exact k.1.2
    exact (n hz).elim
  rcases splitD (succD.mp ij) with ltij|rfl
  · exact transC y (allMissing C h w q _ _ v).1 z x hz.1 (allMissing C h w q _ _ u).1
      yz (ih z ltij t)
  rwa [functional C h q u t]

theorem resultSat (hd : U (fun _ => test) d) (he : V (@emb) e)
    (h : Validated η) (ρ : Nat → N) (hyp : holds η ρ (failure a c))
    (eq : holds η ρ (graphEq a c l g)) : holds η ρ (result a c l g d e) := by
  have w := (failSat C _).mp hyp
  have q := graphSpec C _ eq
  have m := allMissing C h w q
  rw [result,hAnd]
  refine ⟨eq,?_⟩
  simp only [bad,values,ordered,total,entry,lt,missing,yes,before,hAnd,hAll,hImp,hNeg,hEq,
    hEx,hMem,hAr,hd N,he N,C.ha N,C.hc N,ltn,evalPair,ev,es,ez]
  simp (config := {zeta := false}) only [update_self,update_of_ne (by decide : (0:Nat) ≠ 1),
    update_of_ne (by decide : (0:Nat) ≠ 2),update_of_ne (by decide : (0:Nat) ≠ 3),
    update_of_ne (by decide : (1:Nat) ≠ 2),update_of_ne (by decide : (1:Nat) ≠ 3),
    update_of_ne (by decide : (2:Nat) ≠ 3)]
  refine ⟨m,fun i j x y ij u v => descending C h w q i x u j y ij v,?_,
    fun i x u => inclusion x (m i x u).1,?_⟩
  · intro i
    obtain ⟨x,u⟩ := allEntries C h w q i
    exact ⟨x,u,fun _ v => functional C h q v u⟩
  intro i j x y ij u v f
  have k := descending C h w q i x u j y ij v
  rcases compareFits y (m j y v).1 x (m i x u).1 f with rfl|s
  · exact irref _ k
  exact irref x (transC x (m i x u).1 y x (m j y v).1 (m i x u).1 s k)


omit C
open HilbertSyntax (Pattern)
local notation "P" => Pattern.letter
local infixr:50 " ⇒ₚ " => Pattern.imp

theorem introduceSet {b f r : Formula} (u : Nat)
    (p : HilbertTree ACA (b ⟹ f ⟹ r)) : Nonempty (HilbertTree ACA (b ⟹ f ⟹ Formula.exSet u r)) := by
  have t : HilbertTree ACA (Formula.allSet u r.neg ⟹ r.neg) :=
    .instSet u r.neg u _ (by simp [Formula.instSet,show update (id : Nat → Nat) u u = id from update_eq_self _ _,Formula.subst_id,Formula.Alpha])
  exact ⟨.mp (.mp (.taut (n := 4)
    ((P 0 ⇒ₚ P 1 ⇒ₚ P 2) ⇒ₚ (P 3 ⇒ₚ (P 2).neg) ⇒ₚ P 0 ⇒ₚ P 1 ⇒ₚ (P 3).neg)
    ![b,f,r,Formula.allSet u r.neg] (by intro v; simp [Pattern.eval]; grind)) p) t⟩

theorem simpleGraph (a c l g : F) : Simple (graphBody a c l g) := by
  simp [graphBody,Formula.ex,Formula.conj,Simple,simpleRecord]

theorem simpleFailure (a c : F) : Simple (failure a c) := by
  simp [failure,missing,lower,Formula.ex,Formula.conj,Simple]

theorem simpleEq (a c l g : F) : Simple (graphEq a c l g) := by
  simp [graphEq,Formula.iff,Formula.conj,Simple,simpleGraph]

theorem simpleResult (a c l g d e : F) : Simple (result a c l g d e) := by
  simp [result,values,ordered,bad,total,entry,lt,missing,Formula.ex,Formula.conj,Simple,simpleEq]

theorem internalProof (C : Codes a c l g) (hd : U (fun _ => test) d) (he : V (@emb) e) :
    Proves ACA (close (failure a c ⟹ Formula.exSet 1 (result a c l g d e))) := by
  have p : Derives ACA (graphEq a c l g ⟹ failure a c ⟹ result a c l g d e) := by
    apply derive _ (by simp [Simple,simpleEq,simpleFailure,simpleResult])
    intro M st ne η h ρ
    let N : Model := ⟨M,st,ne,⟨pa h⟩⟩
    rw [hImp,hImp]
    exact fun eq w => resultSat (N := N) C hd he h ρ w eq
  have fresh : 1 ∉ (graphBody a c l g).fs := by
    simp [graphBody,record,start,step,lower,missing,lt,Formula.fs,Formula.conj,Formula.ex,Formula.disj]
  have comp : HilbertTree ACA (Formula.exSet 1 (graphEq a c l g)) :=
    unclose _ (.premise _ (comprehension_mem_ACA 0 1 _ (ar (simpleGraph a c l g)) fresh))
  refine ⟨generalizeAll _ (eliminate 1 ?_ (introduceSet 1 p.some).some comp)⟩
  simp [failure,missing,lower,Formula.fs,Formula.conj,Formula.ex,Formula.exSet]

theorem badDescent : BadDescent.expected := by
  obtain ⟨l,ul,hl⟩ := unaryGraph (@fst) Pack.left (fun x => (decodeStd x).1) gf.rep
  obtain ⟨g,ug,hg⟩ := binaryGraph (@get) Records.read getStd gg.rep
  obtain ⟨c,uc,hc⟩ := binaryGraph (@cmp) _ cmpStd gcmp.rep
  obtain ⟨a,ua,ha⟩ := unaryGraph (fun _ => check) _ checkStd gcheck.rep
  obtain ⟨d,ud,hd⟩ := unaryGraph (fun _ => test) _ (fun _ => rfl) gd.rep
  obtain ⟨e,ue,he⟩ := binaryGraph (@emb) _ (fun _ _ => rfl) gemb.rep
  refine ⟨a,c,l,g,d,e,ua,uc,ul,ug,_,_,gd.pr.comp .id (.const 0),gemb.pr,ud,ue,?_,?_,
    internalProof ⟨ha,hc,hl,hg⟩ hd he⟩
  · intro x
    constructor
    · exact fun h => recoverTree x h.symm
    rintro ⟨t,rfl⟩
    exact Eq.symm (codeTree t)
  · intro x y
    constructor
    · intro h
      have m : Fits (N := Graph.std) x y := h.symm
      obtain ⟨s,rfl⟩ := recoverTree x (domain m).1
      obtain ⟨t,rfl⟩ := recoverTree y (domain m).2
      exact ⟨s,t,rfl,rfl,(matchesTree s t).mp m⟩
    rintro ⟨s,t,rfl,rfl,h⟩
    exact Eq.symm ((matchesTree s t).mpr h)

end
end PC2D1.FND04.BadDescent

