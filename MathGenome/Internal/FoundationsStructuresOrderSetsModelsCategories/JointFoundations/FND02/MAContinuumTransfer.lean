import Mathlib.Tactic.MkIffOfInductiveProp
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAContinuumTransfer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
import Mathlib.ModelTheory.Skolem

universe w
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.MAContinuumTransfer
open Core Core.Forcing Core.Names Core.Iterations Core.ForcingSyntax Core.MACodes Core.MAIteration
open Specs.JointFoundations.FND02.MAContinuumTransfer Specs.JointFoundations.FND02.MAContinuum

structure World where
  A : Type w
  ne : Nonempty A
  E : A → A → Prop

instance (M : World) : Nonempty M.A := M.ne

variable {α : Type}
def D (p : ∀ M : World.{w}, (α → M.A) → Prop) :=
  ∃ f : Form α, ∀ (M : World.{w}) v, satisfies M.E f v ↔ p M v

section
variable {p q : ∀ M : World.{w}, (α → M.A) → Prop}

theorem dAnd (a : D p) (b : D q) : D (fun M v => p M v ∧ q M v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f ⊓ g, fun M v => ?_⟩
  let _ := interpret M.E
  exact Formula.realize_inf.trans (and_congr (h M v) (k M v))

theorem dOr (a : D p) (b : D q) : D (fun M v => p M v ∨ q M v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f ⊔ g, fun M v => ?_⟩
  let _ := interpret M.E
  exact Formula.realize_sup.trans (or_congr (h M v) (k M v))

theorem dImp (a : D p) (b : D q) : D (fun M v => p M v → q M v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f.imp g, fun M v => ?_⟩
  let _ := interpret M.E
  exact Formula.realize_imp.trans (imp_congr (h M v) (k M v))

theorem dIff (a : D p) (b : D q) : D (fun M v => p M v ↔ q M v) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  refine ⟨f.iff g, fun M v => ?_⟩
  let _ := interpret M.E
  exact Formula.realize_iff.trans (iff_congr (h M v) (k M v))

theorem dFalse : D (α := α) (fun (_ : World.{w}) _ => False) := ⟨⊥,fun _ _ => Iff.rfl⟩
theorem dMem (i j : α) : D (fun M : World.{w} => fun v => M.E (v i) (v j)) :=
  ⟨Core.mem i j,fun _ _ => Iff.rfl⟩
theorem dEq (i j : α) : D (fun _M : World.{w} => fun v => v i = v j) :=
  ⟨Core.eq i j,fun _ _ => Iff.rfl⟩

variable {r : ∀ M : World.{w}, (α → M.A) → M.A → Prop}
theorem dAll (a : D (α := Option α) (fun M v => r M (fun i => v (some i)) (v none))) :
    D (fun M v => ∀ x, r M v x) := by
  obtain ⟨f,h⟩ := a
  refine ⟨Core.univ f, fun M v => ?_⟩
  let _ := interpret M.E
  exact (univClause v f).trans (forall_congr' fun x => h M (fun i => i.elim x v))

theorem dEx (a : D (α := Option α) (fun M v => r M (fun i => v (some i)) (v none))) :
    D (fun M v => ∃ x, r M v x) := by
  obtain ⟨f,h⟩ := a
  refine ⟨Core.exist f, fun M v => ?_⟩
  let _ := interpret M.E
  exact (existClause v f).trans (exists_congr fun x => h M (fun i => i.elim x v))
end


theorem dGraph (x y z : α) : D (fun M : World.{w} => fun v =>
    graphValue M.E (v x) (v y) (v z)) :=
  ⟨Core.eval x y z,fun M v => (graphFormulas M.E v x y z).2.1⟩
theorem dOn (x y : α) : D (fun M : World.{w} => fun v =>
    graphOn M.E (v x) (v y)) :=
  ⟨functionGraph x y,fun M v => (graphFormulas M.E v x y x).2.2.1⟩
theorem dPair (x y z : α) : D (fun M : World.{w} => fun v =>
    kuratowski M.E (v x) (v y) (v z)) :=
  ⟨Core.pair x y z,fun M v => (graphFormulas M.E v x y z).1⟩

theorem dSat {β : Type} (f : Form β) (r : β → α) :
    D (fun M : World.{w} => fun v => satisfies M.E f (v ∘ r)) := by
  refine ⟨Formula.relabel r f,fun M v => ?_⟩
  let _ := interpret M.E
  exact Formula.realize_relabel

theorem dForce {β : Type} {n} (C : Atomic.Codes) (P R p : α)
    (s : β → α) (t : Tree β n) (b : Fin n → α) :
    D (fun M : World.{w} => fun v =>
      forces M.E C (v P) (v R) Set.univ (v ∘ s) t (v ∘ b) (v p)) := by
  obtain ⟨f,h⟩ := forcingFormula.{w} C t P R p ⊤ s b
  refine ⟨f,fun M v => ?_⟩
  have a := h M.E v
  let _ := interpret M.E
  have e : {x | satisfies M.E (⊤ : Form (Option α)) (fun i => i.elim x v)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Formula.realize_top.mpr trivial
  rwa [e] at a

theorem dTest (T : Atomic.Test) (P R x y p : α) :
    D (fun M : World.{w} => fun v => Atomic.test M.E T (v P) (v R) (v x) (v y) (v p)) := by
  obtain ⟨f,h⟩ := dSat.{w} T ![P,R,x,y,p]
  refine ⟨f,fun M v => (h M v).trans ?_⟩
  unfold Atomic.test
  apply iff_of_eq
  apply congrArg (satisfies M.E _)
  funext i
  fin_cases i <;> rfl

theorem dRel (c : ClassRec.Rel 1) (a x y : α) :
    D (fun M : World.{w} => fun v => instanceRel M.E c (fun _ => v a) (v x) (v y)) := by
  obtain ⟨f,h⟩ := dSat.{w} c (fun i => i.elim y (fun j => j.elim x (fun _ => a)))
  refine ⟨f,fun M v => (h M v).trans ?_⟩
  unfold instanceRel
  apply iff_of_eq
  apply congrArg (satisfies M.E _)
  funext i
  rcases i with _|(_|i) <;> rfl

theorem dRel0 (c : ClassRec.Rel 0) (x y : α) :
    D (fun M : World.{w} => fun v => instanceRel M.E c Fin.elim0 (v x) (v y)) := by
  obtain ⟨f,h⟩ := dSat.{w} c (fun i => i.elim y (fun j => j.elim x Fin.elim0))
  refine ⟨f,fun M v => (h M v).trans ?_⟩
  unfold instanceRel
  apply iff_of_eq
  apply congrArg (satisfies M.E _)
  funext i
  rcases i with _|(_|i) <;> first | rfl | exact Fin.elim0 i


theorem dNumber (C : Atomic.Codes) (P R d cw Q p : α) :
    D (fun M : World.{w} => fun v =>
      forces M.E C (v P) (v R) Set.univ ![v d,v cw,v Q] (.ex Successor.number) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C P R p ![d,cw,Q] (.ex Successor.number) Fin.elim0
  refine ⟨f,fun M v => (h M v).trans ?_⟩
  have a : v ∘ ![d,cw,Q] = ![v d,v cw,v Q] := by funext i; fin_cases i <;> rfl
  have b : v ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 := Subsingleton.elim _ _
  dsimp only
  rw [a,b]

theorem dBranch (C : Atomic.Codes) (P R m l z u q s p : α) (φ : Form (Fin 6)) :
    D (fun M : World.{w} => fun v =>
      forces M.E C (v P) (v R) Set.univ ![v m,v l,v z,v u,v q,v s] (parse φ) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C P R p ![m,l,z,u,q,s] (parse φ) Fin.elim0
  refine ⟨f,fun M v => (h M v).trans ?_⟩
  have a : v ∘ ![m,l,z,u,q,s] = ![v m,v l,v z,v u,v q,v s] := by funext i; fin_cases i <;> rfl
  have b : v ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 := Subsingleton.elim _ _
  dsimp only
  rw [a,b]

theorem dSentence (C : Atomic.Codes) (P R p : α) (φ : L.Sentence) :
    D (fun M : World.{w} => fun v =>
      forces M.E C (v P) (v R) Set.univ Empty.elim (parse φ) Fin.elim0 (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C P R p Empty.elim (parse φ) Fin.elim0
  refine ⟨f,fun M v => (h M v).trans ?_⟩
  have a : v ∘ (Empty.elim : Empty → α) = Empty.elim := Subsingleton.elim _ _
  have b : v ∘ (Fin.elim0 : Fin 0 → α) = Fin.elim0 := Subsingleton.elim _ _
  dsimp only
  rw [a,b]

/- Decompose the predicate under its two binders. Each rule builds an ordinary
proof of formula representability, including under a shifted valuation. -/
open Lean Meta Elab Tactic in
private def deriveD (g : MVarId) : Nat → MetaM Unit
  | 0 => throwError "formula nesting limit exceeded"
  | depth + 1 => g.withContext do
      let goal ← instantiateMVars (← g.getType)
      let p := goal.appArg!
      let (fn,rule) ← lambdaTelescope p fun xs b => do
        let mut b ← Lean.Core.betaReduce b
        for _ in [:80] do
          let n := b.getAppFn.constName?.getD .anonymous
          let zero ← if n == ``instanceRel then isDefEq b.getAppArgs[3]! (mkNatLit 0) else pure false
          let arity := b.getAppArgs[0]?.getD b
          let three ← if n == ``forces then isDefEq arity (mkApp (mkConst ``Fin) (mkNatLit 3)) else pure false
          let custom := (``D).getPrefix ++ (`rule ++ (n.toString.splitOn ".").getLast!.toName)
          let known := (← getEnv).contains custom
          let r := if b.isForall then
              if b.bindingDomain!.isAppOf ``World.A then ``dAll else ``dImp
            else if n == ``World.E then ``dMem
            else if n == ``Exists then ``dEx
            else if n == ``Eq then ``dEq
            else if n == ``And then ``dAnd
            else if n == ``Or then ``dOr
            else if n == ``Iff then ``dIff
            else if n == ``False then ``dFalse
            else if n == ``graphValue then ``dGraph
            else if n == ``graphOn then ``dOn
            else if n == ``kuratowski then ``dPair
            else if n == ``Atomic.test then ``dTest
            else if n == ``instanceRel then
              if zero then ``dRel0 else ``dRel
            else if n == ``forces then
              if three then ``dNumber else if arity.isConstOf ``Empty then ``dSentence else ``dBranch
            else if known then custom else Name.anonymous
          if r != .anonymous then return (← mkLambdaFVars xs b,r)
          let some e ← unfoldDefinition? b | throwError "cannot define {b}"
          b ← Lean.Core.betaReduce e
        throwError "too many unfoldings"
      let g ← g.change (mkApp goal.appFn! fn)
      for t in ← g.applyConst rule do deriveD t depth

open Lean Elab Tactic in
elab "ma_define_formula" : tactic => liftMetaTactic fun g => do
  deriveD g 256
  return []

theorem rule.isPreorder (x y : α) : D (fun M : World.{w} => fun v =>
    isPreorder M.E (v x) (v y)) := by ma_define_formula

theorem dLaws (N : Names.Codes) : D (α := α) (fun M : World.{w} => fun _ =>
    laws M.E N) := by ma_define_formula
theorem dValid (C : Atomic.Codes) : D (α := α) (fun M : World.{w} => fun _ =>
    ∀ P R, isPreorder M.E P R → Mixing.valid M.E C P R) := by ma_define_formula
theorem rule.leastInductive (o : α) :
    D (fun M : World.{w} => fun v => Omega.leastInductive M.E (v o)) := by
  ma_define_formula

theorem rule.sameSize (a b : α) :
    D (fun M : World.{w} => fun v => sameSize M.E (v a) (v b)) := by
  ma_define_formula

theorem rule.isOrdSet (a : α) :
    D (fun M : World.{w} => fun v => isOrdSet M.E (v a)) := by
  ma_define_formula

theorem rule.isSuccessorCardinal (k l : α) :
    D (fun M : World.{w} => fun v => isSuccessorCardinal M.E (v k) (v l)) := by
  ma_define_formula

theorem rule.isName (P x : α) :
    D (fun M : World.{w} => fun v => isName M.E (v P) (v x)) := by
  ma_define_formula

theorem rule.isRestriction (f i x : α) :
    D (fun M : World.{w} => fun v => isRestriction M.E (v f) (v i) (v x)) := by
  ma_define_formula

theorem rule.stage (F i P R B : α) :
    D (fun M : World.{w} => fun v => stage M.E (v F) (v i) (v P) (v R) (v B)) := by
  ma_define_formula

theorem rule.injection (d k f : α) :
    D (fun M : World.{w} => fun v => injection M.E (v d) (v k) (v f)) := by
  ma_define_formula

theorem rule.assigned (f a i b : α) :
    D (fun M : World.{w} => fun v => assigned M.E (v f) (v a) (v i) (v b)) := by
  ma_define_formula

theorem rule.schedule (k f r : α) :
    D (fun M : World.{w} => fun v => schedule M.E (v k) (v f) (v r)) := by
  ma_define_formula

theorem rule.data (u o z b X B P R : α) :
    D (fun M : World.{w} => fun v => Cohen.data M.E (v u) (v o) (v z) (v b) (v X) (v B) (v P) (v R)) := by
  ma_define_formula

theorem rule.cohenCopy (o l z u y d : α) :
    D (fun M : World.{w} => fun v => cohenCopy M.E (v o) (v l) (v z) (v u) (v y) (v d)) := by
  ma_define_formula

theorem rule.nice (N : Names.Codes) (T l i P R X n : α) :
    D (fun M : World.{w} => fun v => nice M.E N (v T) (v l) (v i) (v P) (v R) (v X) (v n)) := by
  ma_define_formula

theorem rule.listing (N : Names.Codes) (T l k i P R X h : α) :
    D (fun M : World.{w} => fun v => listing M.E N (v T) (v l) (v k) (v i) (v P) (v R) (v X) (v h)) := by
  ma_define_formula

theorem rule.below (C : Atomic.Codes) (P R Q S x y p : α) :
    D (fun M : World.{w} => fun v =>
      TwoStep.below M.E C (v P) (v R) (v Q) (v S) (v x) (v y) (v p)) := by
  obtain ⟨f,h⟩ := dForce.{w} C P R p ![S,Q,Q] TwoStep.edge ![y,x]
  refine ⟨f,fun M v => (h M v).trans ?_⟩
  have a : v ∘ ![S,Q,Q] = ![v S,v Q,v Q] := by funext i; fin_cases i <;> rfl
  have b : v ∘ ![y,x] = ![v y,v x] := by funext i; fin_cases i <;> rfl
  dsimp only
  rw [a,b]
  rfl

mk_iff_of_inductive_prop JointFoundations.FND02.Core.TwoStep.Factor JointFoundations.FND02.MAContinuumTransfer.factor_iff
mk_iff_of_inductive_prop JointFoundations.FND02.Core.Iterations.System JointFoundations.FND02.MAContinuumTransfer.system_iff

theorem rule.Factor (C : Atomic.Codes) (P R Q S t : α) :
    D (fun M : World.{w} => fun v =>
      TwoStep.Factor M.E C (v P) (v R) (v Q) (v S) (v t)) := by
  simp only [factor_iff]
  ma_define_formula

theorem rule.small (T p : α) :
    D (fun M : World.{w} => fun v => small M.E false (v T) (v p)) := by
  simp only [Iterations.small, Bool.false_eq_true, ite_false]
  ma_define_formula
theorem rule.legal (C : Atomic.Codes) (F Q i p : α) :
    D (fun M : World.{w} => fun v => legal M.E C (v F) (v Q) (v i) (v p)) := by
  ma_define_formula

theorem rule.compares (C : Atomic.Codes) (F Q S i p q : α) :
    D (fun M : World.{w} => fun v => compares M.E C (v F) (v Q) (v S) (v i) (v p) (v q)) := by
  ma_define_formula

theorem rule.System (C : Atomic.Codes) (a Q S T F : α) :
    D (fun M : World.{w} => fun v => Iterations.System M.E C false (v a) (v Q) (v S) (v T) (v F)) := by
  simp only [system_iff]
  ma_define_formula

theorem rule.iteration (C : Atomic.Codes) (N : Names.Codes) (l a Q S T F : α) :
    D (fun M : World.{w} => fun v => iteration M.E C N (v l) (v a) (v Q) (v S) (v T) (v F)) := by
  ma_define_formula

theorem rule.cccFactors (C : Atomic.Codes) (N : Names.Codes) (o k Q S F : α) :
    D (fun M : World.{w} => fun v => cccFactors M.E C N
 (v o) (v k) (v Q) (v S) (v F)) := by
  ma_define_formula


section
variable {A : Type w} [Nonempty A] (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
local notation "G" => graphValue E

def basic (o l k f r z u X L Q S T F : A) :=
  schedule E k f r ∧ Omega.voidSet E z ∧ Omega.nextSet E z u ∧
  (∃ B, isProduct E l l B ∧ isProduct E B B X ∧ isCardOf E X l) ∧
  iteration E C N l k Q S T F ∧ graphOn E L k ∧
  (∀ a P R D h, stage E F a P R D → G L a h → listing E N T l k a P R X h) ∧
  cccFactors E C N o k Q S F ∧
  (∀ i b P R D t q s, G r i b → stage E F b P R D → isRestriction E T b t →
    G Q b q → G S b s → ∃ y d, cohenCopy E o l z u y d ∧ check E N t y q ∧ check E N t d s) ∧
  ∀ b P R D t q s, (¬ ∃ i, G r i b) → (¬ ∃ x, G f x b) →
    stage E F b P R D → isRestriction E T b t → G Q b q → G S b s →
    ∃ y d, trivial E z y d ∧ check E N t y q ∧ check E N t d s

def witness (φ : Form (Fin 6)) (c : ClassRec.Rel 1) (l z u T a b n U P R t q s : A) :=
  ∃ e m cl cz cu, (∀ x y, G e x y ↔ E x U ∧ E y P ∧ pad E T a b x y) ∧
    Reduction.translates E U P (G e) (Reduction.trName E c e) ∧ Reduction.trName E c e n m ∧
    check E N t l cl ∧ check E N t z cz ∧ check E N t u cu ∧
    forces E C P R Set.univ ![m,cl,cz,cu,q,s] (parse φ) Fin.elim0 t

def result (P R T k : A) :=
  ∃ t, greatest E P R t ∧ isRestriction E T k t ∧
    forces E C P R Set.univ Empty.elim (parse continuum) Fin.elim0 t
end
set_option maxHeartbeats 800000
theorem rule.basic (C : Atomic.Codes) (N : Names.Codes) (o l k f r z u X L Q S T F : α) :
    D (fun M : World.{w} => fun v => basic M.E C N (v o) (v l) (v k) (v f) (v r) (v z) (v u) (v X) (v L) (v Q) (v S) (v T) (v F)) := by
  ma_define_formula

theorem rule.witness (C : Atomic.Codes) (N : Names.Codes) (φ : Form (Fin 6)) (c : ClassRec.Rel 1) (l z u T a b n U P R t q s : α) :
    D (fun M : World.{w} => fun v => witness M.E C N φ c (v l) (v z) (v u) (v T) (v a) (v b) (v n) (v U) (v P) (v R) (v t) (v q) (v s)) := by
  ma_define_formula

theorem rule.result (C : Atomic.Codes) (P R T k : α) :
    D (fun M : World.{w} => fun v => result M.E C (v P) (v R) (v T) (v k)) := by
  ma_define_formula


/-- Elementary agreement, with the smaller world on the left. -/
def Agrees (B A : World.{w}) (j : B.A → A.A) :=
  ∀ {β : Type} (φ : Form β) (v : β → B.A), satisfies B.E φ v ↔ satisfies A.E φ (j ∘ v)

section
variable {B A : World.{w}} {j : B.A → A.A} (h : Agrees B A j)
include h

theorem move {p : ∀ M : World.{w}, (α → M.A) → Prop} (d : D p) (v : α → B.A) :
    p B v ↔ p A (j ∘ v) := by
  obtain ⟨f,hf⟩ := d
  exact (hf B v).symm.trans ((h f v).trans (hf A _))

theorem downSentence (φ : L.Sentence) (a : satisfies A.E φ default) :
    satisfies B.E φ default := by
  apply (h φ default).mpr
  rwa [Unique.eq_default (j ∘ (default : Empty → B.A))]

theorem downGround (C N) (o l k : B.A) (a : Ground A.E C N (j o) (j l) (j k)) :
    Ground B.E C N o l k :=
  ⟨fun σ hσ => downSentence h σ (a.zf σ hσ),downSentence h _ a.ac,downSentence h _ a.gch,
   (move h (rule.leastInductive 0) ![o]).mpr a.omega,
   (move h (rule.isSuccessorCardinal 0 1) ![o,l]).mpr a.first,
   (move h (rule.isSuccessorCardinal 0 1) ![l,k]).mpr a.second,
   (move h (dValid C) (Empty.elim : Empty → B.A)).mpr a.valid,
   (move h (dLaws N) (Empty.elim : Empty → B.A)).mpr a.names⟩

theorem moveStage (F i P R d : B.A) :
    stage B.E F i P R d ↔ stage A.E (j F) (j i) (j P) (j R) (j d) :=
  move h (rule.stage 0 1 2 3 4) ![F,i,P,R,d]

theorem upGraph (f x y : B.A) (g : graphValue B.E f x y) :
    graphValue A.E (j f) (j x) (j y) :=
  (move h (dGraph 0 1 2) ![f,x,y]).mp g

theorem downConstruction (C N φ) (o l k f r z u X L Q S T F : B.A)
    (a : Construction A.E C N φ (j o) (j l) (j k) (j f) (j r) (j z) (j u)
      (j X) (j L) (j Q) (j S) (j T) (j F)) :
    Construction B.E C N φ o l k f r z u X L Q S T F := by
  have b : basic B.E C N o l k f r z u X L Q S T F :=
    (move h (rule.basic C N 0 1 2 3 4 5 6 7 8 9 10 11 12)
      ![o,l,k,f,r,z,u,X,L,Q,S,T,F]).mpr
        ⟨a.plan,a.zero,a.one,a.codes,a.system,a.lists,a.enumerates,a.forced,a.reserved,a.unused⟩
  obtain ⟨plan,zero,one,codes,sys,lists,en,forced,reserved,unused⟩ := b
  refine ⟨plan,zero,one,codes,sys,lists,en,forced,reserved,unused,?_⟩
  intro i₀ i b g n U V d P R D t q s assign list entry earlier later rest qg sg
  -- Choose the standard formula first. Its set witnesses are jointly
  -- existential in a single formula, so Skolem closure suffices.
  obtain ⟨e,c,m,cl,cz,cu,w⟩ := a.scheduled (j i₀) (j i) (j b) (j g) (j n)
    (j U) (j V) (j d) (j P) (j R) (j D) (j t) (j q) (j s)
    ((move h (rule.assigned 0 1 2 3) ![f,i₀,i,b]).mp assign)
    (upGraph h _ _ _ list) (upGraph h _ _ _ entry)
    ((moveStage h _ _ _ _ _).mp earlier) ((moveStage h _ _ _ _ _).mp later)
    ((move h (rule.isRestriction 0 1 2) ![T,b,t]).mp rest)
    (upGraph h _ _ _ qg) (upGraph h _ _ _ sg)
  have hw : witness B.E C N φ c l z u T i₀ b n U P R t q s :=
    (move h (rule.witness C N φ c 0 1 2 3 4 5 6 7 8 9 10 11 12)
      ![l,z,u,T,i₀,b,n,U,P,R,t,q,s]).mpr ⟨e,m,cl,cz,cu,w⟩
  obtain ⟨e',m',cl',cz',cu',w'⟩ := hw
  exact ⟨e',c,m',cl',cz',cu',w'⟩

theorem upResult (C) (P R T k : B.A) :
    result B.E C P R T k → result A.E C (j P) (j R) (j T) (j k) :=
  (move h (rule.result C 0 1 2 3) ![P,R,T,k]).mp
end

private theorem agreeIso (B : World.{w}) (X : Type w) [L.Structure X] (e : B.A ≃ X)
    (he : ∀ {n} (r : L.Relations n) (v : Fin n → B.A),
      Structure.RelMap r (e ∘ v) ↔ B.E (v (Fin.cast r.down.symm 0)) (v (Fin.cast r.down.symm 1)))
    (φ : Form α) (s : α → B.A) :
    satisfies B.E φ s ↔ Formula.Realize φ (e ∘ s) := by
  let _ := interpret B.E
  let iso : B.A ≃[L] X := {
    toEquiv := e
    map_fun' := fun f => nomatch f
    map_rel' := he }
  exact (StrongHomClass.realize_formula iso φ (v := s)).symm

theorem elementaryHull (A : World.{w}) [Countable α] [Nonempty α] (v : α → A.A) :
    ∃ (B : World.{w}) (j : B.A → A.A), Countable B.A ∧ Agrees B A j ∧
      ∀ i, v i ∈ Set.range j := by
  let _ := interpret A.E
  let _ : Countable L.Symbols := by
    change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, PLift (n = 2)))
    infer_instance
  let _ : Countable (Σ n, (L.sum L.skolem₁).Functions n) :=
    Cardinal.mk_le_aleph0_iff.mp (card_functions_sum_skolem₁_le.trans
      (max_le le_rfl Cardinal.mk_le_aleph0))
  let H := (Substructure.closure (L.sum L.skolem₁) (Set.range v)).elementarySkolem₁Reduct
  have hv (i) : v i ∈ H := Substructure.subset_closure (Set.mem_range_self i)
  let B : World.{w} := ⟨H,⟨⟨_,hv (Classical.arbitrary α)⟩⟩,fun x y => A.E x.val y.val⟩
  exact ⟨B,H.subtype,(Set.countable_range v).substructure_closure _,
    fun φ s => (agreeIso B H (_root_.Equiv.refl H) (fun _ _ => Iff.rfl) φ s).trans
      (H.subtype.map_formula φ s).symm,fun i => ⟨⟨_,hv i⟩,rfl⟩⟩

theorem transfer : transfer_type.{w} := by
  intro smallCase A ne E C N o l k ground φ correct f r z u X L Q S T F construction P R d st
  let M : World.{w} := ⟨A,ne,E⟩
  obtain ⟨B,j,hc,h,hv⟩ := elementaryHull M ![o,l,k,f,r,z,u,X,L,Q,S,T,F,P,R,d]
  obtain ⟨o',rfl⟩ : o ∈ Set.range j := hv 0
  obtain ⟨l',rfl⟩ : l ∈ Set.range j := hv 1
  obtain ⟨k',rfl⟩ : k ∈ Set.range j := hv 2
  obtain ⟨f',rfl⟩ : f ∈ Set.range j := hv 3
  obtain ⟨r',rfl⟩ : r ∈ Set.range j := hv 4
  obtain ⟨z',rfl⟩ : z ∈ Set.range j := hv 5
  obtain ⟨u',rfl⟩ : u ∈ Set.range j := hv 6
  obtain ⟨X',rfl⟩ : X ∈ Set.range j := hv 7
  obtain ⟨L',rfl⟩ : L ∈ Set.range j := hv 8
  obtain ⟨Q',rfl⟩ : Q ∈ Set.range j := hv 9
  obtain ⟨S',rfl⟩ : S ∈ Set.range j := hv 10
  obtain ⟨T',rfl⟩ : T ∈ Set.range j := hv 11
  obtain ⟨F',rfl⟩ : F ∈ Set.range j := hv 12
  obtain ⟨P',rfl⟩ : P ∈ Set.range j := hv 13
  obtain ⟨R',rfl⟩ : R ∈ Set.range j := hv 14
  obtain ⟨d',rfl⟩ : d ∈ Set.range j := hv 15
  apply upResult h C P' R' T' k'
  exact smallCase B.E C N o' l' k' (downGround h C N o' l' k' ground) φ correct
    f' r' z' u' X' L' Q' S' T' F'
    (downConstruction h C N φ o' l' k' f' r' z' u' X' L' Q' S' T' F' construction)
    P' R' d' ((moveStage h F' k' P' R' d').mpr st)

end JointFoundations.FND02.MAContinuumTransfer
