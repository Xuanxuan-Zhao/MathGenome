import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C04_02

namespace PC2D1.FND04.TheoryT.C04_03
open Expr Judgment LiftT
open Classical (choice)
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {B : Book} {b c : Table} {e t u : Expr} {i : Nat} {d : Decl}

theorem eVar (b : Table) (i) : expand b (var i) = var i := rfl
theorem eAtom (b : Table) (h) : expand b (atom h) = atom h := rfl
theorem eScope (b : Table) (e) : expand b (scope e) = scope (expand b e) := rfl

theorem eJoin (r : Raw B t) (b : Table) (u) :
    expand b (join t u) = join (expand b t) (expand b u) := by
  cases r with
  | @constant h h₁ => cases h <;> first | rfl | exact False.elim h₁
  | _ => rfl

theorem ePack (b : Table) (s) : (fold b (pack s)).2 = s.map (expand b) := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (List.cons (expand b a)) ih

theorem eCall (b : Table) (i s) : expand b (call i s) = inst (b i) (s.map (expand b)) :=
  congrArg (inst (b i)) (ePack b s)

theorem sCall (σ : Nat → Expr) (i s) :
    subst σ (call i s) = call i (s.map (subst σ)) := by
  have h : subst σ (pack s) = pack (s.map (subst σ)) := by
    induction s <;> simp_all [pack, subst]
  exact congrArg (join (atom (.extra i))) h

theorem rCall (ρ : Nat → Nat) (i s) :
    rename ρ (call i s) = call i (s.map (rename ρ)) := by
  have h : rename ρ (pack s) = pack (s.map (rename ρ)) := by
    induction s <;> simp_all [pack, rename]
  exact congrArg (join (atom (.extra i))) h

theorem Raw.ren (r : Raw B e) (ρ) : Raw B (rename ρ e) := by
  induction r generalizing ρ with
  | «variable» => exact .variable _
  | constant h => exact .constant h
  | binary _ _ l r => exact .binary (l _) (r _)
  | bind _ h => exact .bind (h _)
  | use h n _ ih =>
    rw [rCall]
    refine .use h (by simpa using n) ?_
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ih x hx _

theorem rawLift {σ} (h : ∀ i, Raw B (σ i)) : ∀ i, Raw B (liftSub σ i)
  | 0 => .variable _
  | i+1 => (h i).ren _

theorem Raw.sub (r : Raw B e) {σ} (h : ∀ i, Raw B (σ i)) : Raw B (subst σ e) := by
  induction r generalizing σ with
  | «variable» => exact h _
  | constant p => exact .constant p
  | binary _ _ l r => exact .binary (l h) (r h)
  | bind _ ih => exact .bind (ih (rawLift h))
  | use g n _ ih =>
    rw [sCall]
    refine .use g (by simpa using n) ?_
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact ih x hx h

theorem rawEnv (k) {s : List Expr} (h : ∀ a ∈ s, Raw B a) : ∀ i, Raw B (env k s i) := by
  induction s with
  | nil => exact fun _ => .variable _
  | cons a s ih =>
    rintro (_|i)
    · exact h a (by simp)
    · exact ih (fun x hx => h x (by simp [hx])) i

theorem Raw.weaken (r : Raw B e) (d : Decl) : Raw (d :: B) e := by
  induction r with
  | «variable» => exact .variable _
  | constant h => exact .constant h
  | binary _ _ l r => exact .binary l r
  | bind _ h => exact .bind h
  | use g n _ ih => exact .use (.prior g) n ih

theorem agree (r : Raw B e) (h : ∀ ⦃i d⦄, Entry B i d → b i = c i) :
    expand b e = expand c e := by
  induction r with
  | binary l _ p q => rw [eJoin l, eJoin l, p, q]
  | bind _ p => rw [eScope, eScope, p]
  | use g _ _ ih => rw [eCall, eCall, h g, List.map_congr_left ih]
  | _ => rfl

structure Sound (B : Book) (b : Table) : Prop where
  typed : ∀ ⦃i d⦄, Entry B i d →
    T (has (d.params.map (expand b)) (b i) (d.classifier.map (expand b)))
  body : ∀ ⦃i d⦄, Entry B i d → b i = expand b d.body
  raw : ∀ ⦃i d⦄, Entry B i d → Raw B d.body ∧ ∀ A ∈ d.classifier, Raw B A

theorem interchange (p : Sound B b) (g : Entry B i d) {s : List Expr}
    (n : s.length = d.params.length) (σ : Nat → Expr) :
    subst σ (inst (b i) s) = inst (b i) (s.map (subst σ)) := by
  unfold inst
  rw [ss]
  apply substAgree (p.typed g)
  intro j hj
  rw [List.length_map, ← n] at hj
  dsimp only
  rw [C04_01.envAt s j hj, C04_01.envAt _ j (by simpa using hj), List.getElem_map]

theorem eRename (p : Sound B b) (r : Raw B e) (ρ) :
    expand b (rename ρ e) = rename ρ (expand b e) := by
  induction r generalizing ρ with
  | binary l _ x y => rw [rename, eJoin (l.ren ρ), eJoin l, rename, x, y]
  | bind _ ih => rw [rename, eScope, eScope, rename, ih]
  | @use i d s g n _ ih =>
    rw [rCall, eCall, eCall]
    have eq (a : Expr) : subst (fun j => var (ρ j)) a = rename ρ a := by
      rw [← sr var ρ a, varSub]
    rw [← eq, interchange p g (by simpa using n), List.map_map, List.map_map]
    exact congrArg (inst _) (List.map_congr_left fun a ha => (ih a ha ρ).trans (eq _).symm)
  | _ => rfl

theorem eSub (p : Sound B b) (r : Raw B e) (σ) (h : ∀ i, Raw B (σ i)) :
    expand b (subst σ e) = subst (fun i => expand b (σ i)) (expand b e) := by
  induction r generalizing σ with
  | «variable» => rfl
  | constant => rfl
  | binary l _ x y => rw [subst, eJoin (l.sub h), eJoin l, subst, x σ h, y σ h]
  | bind _ ih =>
    rw [subst, eScope, eScope, subst, ih _ (rawLift h)]
    have eq : (fun i => expand b (liftSub σ i)) = liftSub (fun i => expand b (σ i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact eRename p (h i) _
    rw [eq]
  | use g n _ ih =>
    rw [sCall, eCall, eCall, interchange p g (by simpa using n), List.map_map, List.map_map]
    exact congrArg (inst _) (List.map_congr_left fun a ha => ih a ha σ h)

theorem eEnv (b : Table) (k) (s : List Expr) :
    (fun i => expand b (env k s i)) = env k (s.map (expand b)) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun ih i

theorem eInst (p : Sound B b) (r : Raw B e) (s) (h : ∀ a ∈ s, Raw B a) :
    expand b (inst e s) = inst (expand b e) (s.map (expand b)) := by
  unfold inst
  rw [eSub p r _ (rawEnv 0 h), eEnv]

theorem eAt (p : Sound B b) (k) (r : Raw B e) (a : Raw B t) :
    expand b (atNew k e t) = atNew k (expand b e) (expand b t) := by
  unfold atNew
  rw [eSub p r _ (rawEnv k (s := [t]) (by simpa using a)), eEnv]
  rfl

theorem rInst (r : Raw B e) {s} (h : ∀ a ∈ s, Raw B a) : Raw B (inst e s) :=
  r.sub (rawEnv _ h)

theorem rAt (r : Raw B e) {k} (a : Raw B t) : Raw B (atNew k e t) :=
  r.sub (rawEnv k (s := [t]) (by simpa using a))

theorem rawCons {s : List Expr} (a : Raw B t) (h : ∀ x ∈ s, Raw B x) :
    ∀ x ∈ t :: s, Raw B x := by simpa using And.intro a h

theorem rawNil : ∀ x ∈ ([] : List Expr), Raw B x := by simp

local macro "proveRaw" : tactic => `(tactic|
  (repeat' first | assumption | apply Raw.binary | apply Raw.bind | apply Raw.«variable» | (apply Raw.constant; simp only [ordinary]) | apply rInst | apply rAt | apply Raw.ren | refine rawCons ?_ ?_ | exact rawNil))

def mapArg (b : Table) (a : Arg) : Arg :=
  ⟨a.localCtx.map (expand b), expand b a.expr, a.classifier.map (expand b)⟩

local macro "expandRule" book:ident p:ident : tactic => `(tactic|
  (simp (disch := proveRaw) only [mapArg, List.map_cons, List.map_nil, Option.map,
     eVar, eAtom, eScope, eJoin (B := $book), eRename $p, eAt $p, eInst $p, up, under,
     Syntax.pi, Syntax.sigma, Syntax.tree, Syntax.lam, Syntax.app, Syntax.pair, Syntax.fst, Syntax.snd, Syntax.ident, Syntax.refl, Syntax.based, Syntax.void, Syntax.unit, Syntax.nat, Syntax.univ, Syntax.star, Syntax.plus, Syntax.left, Syntax.right, Syntax.zero, Syntax.succ, Syntax.abort, Syntax.unitRec, Syntax.cases, Syntax.natRec, Syntax.el, Syntax.cVoid, Syntax.cUnit, Syntax.cNat, Syntax.cPlus, Syntax.cPi, Syntax.cSigma, Syntax.cTree, Syntax.cId, Syntax.sup, Syntax.treeRec, Syntax.arr, Syntax.ihType, Syntax.stepResult, Syntax.recursiveSection]))


theorem expandForm (p : Sound B b) {h xs t C} (f : Form h xs t C)
    (r : ∀ i : Fin xs.length, Raw B xs[i].expr) :
    Form h (xs.map (mapArg b)) (expand b t) (C.map (expand b)) ∧ Raw B t := by
  cases f
  case pi A B₁ =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.pi
  case sigma A B₁ =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.sigma
  case tree A B₁ =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.tree
  case lam A B₁ b =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawb : Raw B b := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.lam
  case app A B₁ f a =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawf : Raw B f := r ⟨2, by simp⟩
    have rawa : Raw B a := r ⟨3, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.app
  case pair A B₁ a b =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawa : Raw B a := r ⟨2, by simp⟩
    have rawb : Raw B b := r ⟨3, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.pair
  case fst A B₁ v =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawv : Raw B v := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.fst
  case snd A B₁ v =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawv : Raw B v := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.snd
  case ident A a b =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawa : Raw B a := r ⟨1, by simp⟩
    have rawb : Raw B b := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.ident
  case refl A a =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawa : Raw B a := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.refl
  case based A a D d b q =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawa : Raw B a := r ⟨1, by simp⟩
    have rawD : Raw B D := r ⟨2, by simp⟩
    have rawd : Raw B d := r ⟨3, by simp⟩
    have rawb : Raw B b := r ⟨4, by simp⟩
    have rawq : Raw B q := r ⟨5, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.based
  case void  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.void
  case unit  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.unit
  case nat  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.nat
  case univ  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.univ
  case star  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.star
  case plus A B₁ =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.plus
  case left A B₁ a =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawa : Raw B a := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.left
  case right A B₁ b =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawb : Raw B b := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.right
  case zero  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.zero
  case succ n =>
    have rawn : Raw B n := r ⟨0, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.succ
  case abort D t =>
    have rawD : Raw B D := r ⟨0, by simp⟩
    have rawt : Raw B t := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.abort
  case unitRec D d t =>
    have rawD : Raw B D := r ⟨0, by simp⟩
    have rawd : Raw B d := r ⟨1, by simp⟩
    have rawt : Raw B t := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.unitRec
  case cases A B₁ D l r₁ t =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawD : Raw B D := r ⟨2, by simp⟩
    have rawl : Raw B l := r ⟨3, by simp⟩
    have rawr : Raw B r₁ := r ⟨4, by simp⟩
    have rawt : Raw B t := r ⟨5, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cases
  case natRec D z s t =>
    have rawD : Raw B D := r ⟨0, by simp⟩
    have rawz : Raw B z := r ⟨1, by simp⟩
    have raws : Raw B s := r ⟨2, by simp⟩
    have rawt : Raw B t := r ⟨3, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.natRec
  case el a =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.el
  case cVoid  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cVoid
  case cUnit  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cUnit
  case cNat  =>
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cNat
  case cPlus a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cPlus
  case cPi a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cPi
  case cSigma a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cSigma
  case cTree a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cTree
  case cId a u v =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawu : Raw B u := r ⟨1, by simp⟩
    have rawv : Raw B v := r ⟨2, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.cId
  case sup A B₁ a f =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawa : Raw B a := r ⟨2, by simp⟩
    have rawf : Raw B f := r ⟨3, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.sup
  case treeRec A B₁ D d w =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawD : Raw B D := r ⟨2, by simp⟩
    have rawd : Raw B d := r ⟨3, by simp⟩
    have raww : Raw B w := r ⟨4, by simp⟩
    refine ⟨?_, by proveRaw⟩
    expandRule B p
    apply Form.treeRec

theorem expandCompute (p : Sound B b) {h xs t u C} (f : Compute h xs t u C)
    (r : ∀ i : Fin xs.length, Raw B xs[i].expr) :
    Compute h (xs.map (mapArg b)) (expand b t) (expand b u) (C.map (expand b)) := by
  cases f
  case beta A B₁ b a =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawb : Raw B b := r ⟨2, by simp⟩
    have rawa : Raw B a := r ⟨3, by simp⟩
    expandRule B p
    apply Compute.beta
  case eta A B₁ =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawf : Raw B u := r ⟨2, by simp⟩
    expandRule B p
    apply Compute.eta
  case first A B₁ b =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawa : Raw B u := r ⟨2, by simp⟩
    have rawb : Raw B b := r ⟨3, by simp⟩
    expandRule B p
    apply Compute.first
  case second A B₁ a =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawa : Raw B a := r ⟨2, by simp⟩
    have rawb : Raw B u := r ⟨3, by simp⟩
    expandRule B p
    apply Compute.second
  case pairEta A B₁ =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawv : Raw B u := r ⟨2, by simp⟩
    expandRule B p
    apply Compute.pairEta
  case basedRefl A a D =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawa : Raw B a := r ⟨1, by simp⟩
    have rawD : Raw B D := r ⟨2, by simp⟩
    have rawd : Raw B u := r ⟨3, by simp⟩
    expandRule B p
    apply Compute.basedRefl
  case atStar D =>
    have rawD : Raw B D := r ⟨0, by simp⟩
    have rawd : Raw B u := r ⟨1, by simp⟩
    expandRule B p
    apply Compute.atStar
  case left A B₁ D l r₁ a =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawD : Raw B D := r ⟨2, by simp⟩
    have rawl : Raw B l := r ⟨3, by simp⟩
    have rawr : Raw B r₁ := r ⟨4, by simp⟩
    have rawa : Raw B a := r ⟨5, by simp⟩
    expandRule B p
    apply Compute.left
  case right A B₁ D l r₁ b =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawD : Raw B D := r ⟨2, by simp⟩
    have rawl : Raw B l := r ⟨3, by simp⟩
    have rawr : Raw B r₁ := r ⟨4, by simp⟩
    have rawb : Raw B b := r ⟨5, by simp⟩
    expandRule B p
    apply Compute.right
  case atZero D s =>
    have rawD : Raw B D := r ⟨0, by simp⟩
    have rawz : Raw B u := r ⟨1, by simp⟩
    have raws : Raw B s := r ⟨2, by simp⟩
    expandRule B p
    apply Compute.atZero
  case atSucc D z s n =>
    have rawD : Raw B D := r ⟨0, by simp⟩
    have rawz : Raw B z := r ⟨1, by simp⟩
    have raws : Raw B s := r ⟨2, by simp⟩
    have rawn : Raw B n := r ⟨3, by simp⟩
    expandRule B p
    apply Compute.atSucc
  case atSup A B₁ D d a f =>
    have rawA : Raw B A := r ⟨0, by simp⟩
    have rawB : Raw B B₁ := r ⟨1, by simp⟩
    have rawD : Raw B D := r ⟨2, by simp⟩
    have rawd : Raw B d := r ⟨3, by simp⟩
    have rawa : Raw B a := r ⟨4, by simp⟩
    have rawf : Raw B f := r ⟨5, by simp⟩
    expandRule B p
    apply Compute.atSup
  case cVoid  =>
    expandRule B p
    apply Compute.cVoid
  case cUnit  =>
    expandRule B p
    apply Compute.cUnit
  case cNat  =>
    expandRule B p
    apply Compute.cNat
  case cPlus a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    expandRule B p
    apply Compute.cPlus
  case cPi a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    expandRule B p
    apply Compute.cPi
  case cSigma a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    expandRule B p
    apply Compute.cSigma
  case cTree a b =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawb : Raw B b := r ⟨1, by simp⟩
    expandRule B p
    apply Compute.cTree
  case cId a u v =>
    have rawa : Raw B a := r ⟨0, by simp⟩
    have rawu : Raw B u := r ⟨1, by simp⟩
    have rawv : Raw B v := r ⟨2, by simp⟩
    expandRule B p
    apply Compute.cId

def SyntaxOK (B : Book) : Judgment → Prop
  | valid Γ => ∀ A ∈ Γ, Raw B A
  | has _ t _ => Raw B t
  | equal .. => True

def Result (B : Book) (b : Table) (j : Judgment) :=
  T (translate (expand b) j) ∧ SyntaxOK B j

variable {Γ Δ : Ctx} {s τ : List Expr} {ps : List Judgment}

theorem mappedInputs (p : Sound B b) (a : Inputs Γ Δ s τ ps)
    (h : ∀ j ∈ ps, Result B b j) :
    (∀ x ∈ s, Raw B x) ∧ (∀ x ∈ τ, Raw B x) ∧
    EqualSub base (Γ.map (expand b)) (Δ.map (expand b))
      (s.map (expand b)) (τ.map (expand b)) := by
  induction a with
  | nil => exact ⟨rawNil, rawNil, .nil (h (valid Γ) (by simp)).1⟩
  | @cons Δ s t ps A a z _ ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨ha, hx, hy, he, hp⟩ := h
    obtain ⟨rs, rt, eq⟩ := ih hp
    refine ⟨rawCons hx.2 rs, rawCons hy.2 rt, .cons eq ha.1 ?_ ?_ ?_⟩
    · rw [← eInst p (show Raw B A from ha.2) s rs]
      exact hx.1
    · rw [← eInst p (show Raw B A from ha.2) t rt]
      exact hy.1
    · rw [← eInst p (show Raw B A from ha.2) s rs]
      exact he.1

theorem leftTyped (a : EqualSub base Γ Δ s τ) : TypedSub base Γ Δ s := by
  induction a with
  | nil h => exact .nil h
  | cons _ h t _ _ ih => exact .cons ih h t

theorem eClassifier (p : Sound B b) (g : Entry B i d) (h : ∀ x ∈ s, Raw B x) :
    (d.classifier.map (fun A => inst A s)).map (expand b) =
    (d.classifier.map (expand b)).map (subst (env 0 (s.map (expand b)))) := by
  have r := (p.raw g).2
  generalize d.classifier = C at *
  cases C with
  | none => rfl
  | some A => exact congrArg some (eInst p (r A rfl) s h)

theorem mappedExtra (p : Sound B b) {j} (a : Extra B ps j)
    (h : ∀ j ∈ ps, Result B b j) : Result B b j := by
  cases a with
  | intro g x =>
    obtain ⟨rs, _, q⟩ := mappedInputs p x h
    have t := leftTyped q
    refine ⟨?_, Raw.use g (by simpa using (sizeSub t).symm) rs⟩
    rw [translate, eCall, eClassifier p g rs]
    exact (C04_01.substitution t []).has (p.typed g)
  | unfoldDef g x =>
    obtain ⟨rs, _, q⟩ := mappedInputs p x h
    refine ⟨?_, True.intro⟩
    rw [translate, eCall, eClassifier p g rs, eInst p (p.raw g).1 _ rs, ← p.body g]
    exact ⟨.reflexive (choice ((C04_01.substitution (leftTyped q) []).has (p.typed g)))⟩
  | congr g x =>
    obtain ⟨rs, _, q⟩ := mappedInputs p x h
    refine ⟨?_, True.intro⟩
    rw [translate, eCall, eCall, eClassifier p g rs]
    exact (C04_01.replacement q []).has (p.typed g)

noncomputable def mappedChecks {xs : List Arg}
    (h : ∀ i : Fin xs.length, Result B b (Arg.check Γ xs[i])) :
    ∀ i : Fin (xs.map (mapArg b)).length,
      Deriv base (Arg.check (Γ.map (expand b)) (xs.map (mapArg b))[i]) := by
  intro i
  have d := (h ⟨i.val, by simpa using i.isLt⟩).1
  apply choice
  simpa only [getElem_fin, List.getElem_map, Arg.check, mapArg, translate, List.map_append, T, Provable] using d

noncomputable def mappedCompares {xs ys : List Arg}
    (h : ∀ i : Fin (List.zipWith (Arg.compare Γ) xs ys).length,
      Result B b (List.zipWith (Arg.compare Γ) xs ys)[i]) :
    let zs := List.zipWith (Arg.compare (Γ.map (expand b))) (xs.map (mapArg b)) (ys.map (mapArg b))
    ∀ i : Fin zs.length, Deriv base zs[i] := by
  dsimp only
  intro i
  have d := (h ⟨i.val, by simpa using i.isLt⟩).1
  apply choice
  simpa only [getElem_fin, List.getElem_zipWith, List.getElem_map,
    Arg.compare, mapArg, translate, List.map_append, T, Provable] using d

theorem preserve (p : Sound B b) {j} (d : Deriv (rules B) j) : Result B b j := by
  induction d with
  | empty => exact ⟨⟨.empty⟩,rawNil⟩
  | extend _ _ v a => exact ⟨⟨.extend (choice v.1) (choice a.1)⟩,rawCons a.2 v.2⟩
  | @lookup Γ i A _ h v =>
    have r : Raw B A := v.2 A (List.mem_of_getElem? h)
    refine ⟨?_, .variable i⟩
    unfold tm up
    rw [translate, Option.map, eRename p r]
    exact ⟨.lookup (choice v.1) (by rw [List.getElem?_map, h]; rfl)⟩
  | form ok f _ _ v a =>
    obtain ⟨g,r⟩ := expandForm p f (fun i => (a i).2)
    exact ⟨⟨.form ok g (choice v.1) (mappedChecks a)⟩,r⟩
  | compute ok f _ _ v a =>
    have g := expandCompute p f (fun i => (a i).2)
    exact ⟨⟨.compute ok g (choice v.1) (mappedChecks a)⟩,True.intro⟩
  | congr ok f g len _ _ _ _ v x y z =>
    have fx := (expandForm p f (fun i => (x i).2)).1
    have gy := (expandForm p g (fun i => (y i).2)).1
    exact ⟨⟨.congr ok fx gy (by simpa using len) (choice v.1)
      (mappedChecks x) (mappedChecks y) (mappedCompares z)⟩,True.intro⟩
  | reflexive _ a => exact ⟨⟨.reflexive (choice a.1)⟩,True.intro⟩
  | symmetric _ a => exact ⟨⟨.symmetric (choice a.1)⟩,True.intro⟩
  | transitive _ _ a c => exact ⟨⟨.transitive (choice a.1) (choice c.1)⟩,True.intro⟩
  | convert _ _ a c => exact ⟨⟨.convert (choice a.1) (choice c.1)⟩,a.2⟩
  | convertEq _ _ a c => exact ⟨⟨.convertEq (choice a.1) (choice c.1)⟩,True.intro⟩
  | additional g _ h =>
    apply mappedExtra p g
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hj
    exact h ⟨i,hi⟩

theorem Entry.lt (g : Entry B i d) : i < B.length := by
  induction g with
  | here => exact Nat.lt_succ_self _
  | prior _ ih => exact Nat.lt_succ_of_lt ih

theorem stable {a : Decl} (g : Entry B i d) : compile (a :: B) i = compile B i := by
  simp [compile, Nat.ne_of_lt g.lt]

theorem sameOption {C : Option Expr} {f g : Expr → Expr}
    (h : ∀ a ∈ C, f a = g a) : C.map f = C.map g := by
  cases C with
  | none => rfl
  | some a => exact congrArg some (h a rfl)

theorem parameters (o : Ordered B) (g : Entry B i d) :
    ∀ A ∈ d.params, Raw B A := by
  induction o generalizing i d with
  | nil => cases g
  | add _ r _ _ _ ih =>
    cases g with
    | here => exact fun A h => (r A h).weaken _
    | prior g => exact fun A h => (ih g A h).weaken _

theorem sound (o : Ordered B) : Sound B (compile B) := by
  induction o with
  | nil => constructor <;> intro i d g <;> cases g
  | @add B a o rp rt rc h ih =>
    have keep {e} (r : Raw B e) : expand (compile (a :: B)) e = expand (compile B) e :=
      agree r (fun _ _ g => stable g)
    have lift {d : Decl} (r : ∀ x ∈ d.params, Raw B x) (c : ∀ x ∈ d.classifier, Raw B x)
        {t} (v : T (has (d.params.map (expand (compile B))) t
          (d.classifier.map (expand (compile B))))) :
        T (has (d.params.map (expand (compile (a :: B)))) t
          (d.classifier.map (expand (compile (a :: B))))) := by
      rw [List.map_congr_left (fun x hx => keep (r x hx)),
        sameOption (fun x hx => keep (c x hx))]
      exact v
    constructor
    · intro i d g
      cases g with
      | here =>
        rw [show compile (a :: B) B.length = expand (compile B) a.body by simp [compile]]
        exact lift (d := a) rp rc (preserve ih (choice h)).1
      | prior g =>
        rw [stable g]
        exact lift (parameters o g) (ih.raw g).2 (ih.typed g)
    · intro i d g
      cases g with
      | here => rw [keep rt]; simp [compile]
      | prior g => rw [stable g, keep (ih.raw g).1, ih.body g]
    · intro i d g
      cases g with
      | here => exact ⟨rt.weaken _, fun x hx => (rc x hx).weaken _⟩
      | prior g => exact ⟨(ih.raw g).1.weaken _, fun x hx => ((ih.raw g).2 x hx).weaken _⟩

theorem unchanged (b : Table) (r : Raw [] e) : expand b e = e := by
  induction r with
  | binary l _ x y => rw [eJoin l, x, y]
  | bind _ x => rw [eScope, x]
  | use g => cases g
  | _ => rfl

theorem original (b : Table) {j} (h : Old j) : translate (expand b) j = j := by
  have ctx {Γ : Ctx} (r : ∀ a ∈ Γ, Raw [] a) : Γ.map (expand b) = Γ :=
    (List.map_congr_left (g := id) (fun x hx => unchanged b (r x hx))).trans (List.map_id _)
  have cls {C : Option Expr} (r : ∀ a ∈ C, Raw [] a) : C.map (expand b) = C := by
    cases C with
    | none => rfl
    | some a => exact congrArg some (unchanged b (r a rfl))
  cases j with
  | valid Γ => rw [translate, ctx h]
  | has Γ t C => rw [translate, ctx h.1, unchanged b h.2.1, cls h.2.2]
  | equal Γ t u C =>
    rw [translate, ctx h.1, unchanged b h.2.1, unchanged b h.2.2.1, cls h.2.2.2]

theorem expansion : Expected.expansion := by
  intro B o
  have p := sound o
  refine ⟨?_, fun r => eSub p r, fun r => eInst p r,
    fun h => (preserve p (choice h)).1, ?_⟩
  · intro i d g s
    rw [eCall, p.body g]
  · intro j r
    have eq := original (compile B) r
    exact ⟨eq, fun h => eq ▸ (preserve p (choice h)).1⟩

end PC2D1.FND04.TheoryT.C04_03
