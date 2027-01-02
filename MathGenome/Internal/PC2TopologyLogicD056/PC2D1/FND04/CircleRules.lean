import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CircleRules
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PathOps

namespace PC2D1.FND04.TheoryT.CircleRules
open Judgment Expr Syntax PathOps LiftT
open Classical (choice)
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false
namespace Interface
def Extra := CircleRules.Extra
def rules := CircleRules.rules
def recursor := CircleRules.recursor
end Interface
theorem extension : Expected.extension := ⟨fun _ => trivial, fun _ => trivial, id⟩

variable {R : Rules} {Γ : Ctx} {A Y x y z p q u v f t D w a c : Expr}
structure Context (R : Rules) (Γ : Ctx) : Prop where
  inc : Includes R
  ok : Provable R (valid Γ)
abbrev Ty (R : Rules) (Γ : Ctx) (A : Expr) := Provable R (ty Γ A)
abbrev M (R : Rules) (Γ : Ctx) (t A : Expr) := Provable R (tm Γ t A)
abbrev E (R : Rules) (Γ : Ctx) (t u A : Expr) := Provable R (tmEq Γ t u A)
abbrev EqT (R : Rules) (Γ : Ctx) (A B : Expr) := Provable R (tyEq Γ A B)
theorem add {ps j} (h : Includes R) (r : Extra ps j)
    (d : ∀ i : Fin ps.length, Provable R ps[i]) : Provable R j :=
  ⟨.additional (h.2.2 r) (fun i => choice (d i))⟩
theorem inductionRule : Expected.inductionRule := by
  intro R h Γ D d q g m i l
  have a : ∀ i : Fin (dataPrem Γ D d q).length, Provable R (dataPrem Γ D d q)[i] :=
    Fin.cases g (Fin.cases m (Fin.cases i (Fin.cases l (fun n => Fin.elim0 n))))
  exact ⟨add h (.ind ..) a, add h (.baseEq ..) a, add h (.pathEq ..) a⟩

theorem cancelUp (x t : Expr) : inst (up 1 t) [x] = t := by
  rw [inst,envUp,envNil,upZero]
theorem subApd (σ : Nat → Expr) (A D f x y p : Expr) :
    subst σ (apd A D f x y p) =
    apd (subst σ A) (subst (liftSub σ) D) (subst σ f) (subst σ x) (subst σ y) (subst σ p) := by
  have h (D : Expr) : subst (liftSub (liftSub (liftSub σ))) (under 1 2 D) =
      under 1 2 (subst (liftSub σ) D) := underComm 1 2 σ D
  simp only [apd,based,subst,apdMotive,subId,subInst,subtr,subapp,subrefl,h,comm02,liftZero,liftSucc]
  rfl
theorem subCorr (σ : Nat → Expr) (A Y x y p u v q : Expr) :
    subst σ (corrected A Y x y p u v q) =
    corrected (subst σ A) (subst σ Y) (subst σ x) (subst σ y) (subst σ p)
      (subst σ u) (subst σ v) (subst σ q) := by
  simp only [corrected,based,subst,subId,subtr,comm01,comm02,liftZero,liftSucc]
  rfl
theorem stable : Expected.stable := by
  intro σ D d q Y
  dsimp only
  simp only [recLoop,recursor,loopType,over,subId,subInst,subtr,subapp,subApd,subap,
    sectionTerm,loopProof,subst,subCorr,comm01,S,el,code,b,loop,and_self]
  <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem same {C} (h : Provable R (has Γ t C)) : Provable R (equal Γ t t C) :=
  ⟨.reflexive (choice h)⟩
theorem rev {C} (h : Provable R (equal Γ x y C)) : Provable R (equal Γ y x C) :=
  ⟨.symmetric (choice h)⟩
theorem cv (h : M R Γ t A) (e : EqT R Γ A Y) : M R Γ t Y :=
  ⟨.convert (choice h) (choice e)⟩
namespace Context
variable (g : Context R Γ)
include g
theorem form {h xs C} (r : Form h xs t C)
    (d : ∀ i : Fin xs.length, Provable R (Arg.check Γ xs[i])) : Provable R (has Γ t C) :=
  ⟨.form (g.inc.1 _) r (choice g.ok) (fun i => choice (d i))⟩
theorem ext (a : Ty R Γ A) : Context R (A :: Γ) :=
  ⟨g.inc, ⟨.extend (choice g.ok) (choice a)⟩⟩
theorem wk (a : Ty R Γ A) (d : Ty R Γ Y) : Ty R (A :: Γ) (up 1 Y) :=
  add g.inc (.weaken Γ A Y none) (Fin.cases g.ok (Fin.cases a (Fin.cases d (fun n => Fin.elim0 n))))
theorem wm (a : Ty R Γ A) (d : M R Γ t Y) : M R (A :: Γ) (up 1 t) (up 1 Y) :=
  add g.inc (.weaken Γ A t (some Y)) (Fin.cases g.ok (Fin.cases a (Fin.cases d (fun n => Fin.elim0 n))))
theorem vz (a : Ty R Γ A) : M R (A :: Γ) (var 0) (up 1 A) :=
  ⟨.lookup (choice (g.ext a).ok) rfl⟩
theorem ids (a : Ty R Γ A) (i : M R Γ x A) (j : M R Γ y A) : Ty R Γ (ident A x y) :=
  g.form (.ident ..) (Fin.cases a (Fin.cases i (Fin.cases j (fun n => Fin.elim0 n))))
theorem rfT (a : Ty R Γ A) (i : M R Γ x A) : M R Γ (refl A x) (ident A x x) :=
  g.form (.refl ..) (Fin.cases a (Fin.cases i (fun n => Fin.elim0 n)))
theorem idEq (a : Ty R Γ A) (i : M R Γ x A) (j : M R Γ y A)
    (k : M R Γ u A) (l : M R Γ v A) (e : E R Γ x u A) (s : E R Γ y v A) :
    EqT R Γ (ident A x y) (ident A u v) :=
  ⟨.congr (g.inc.1 _) (.ident A x y) (.ident A u v) rfl (choice g.ok)
    (Fin.cases (choice a) (Fin.cases (choice i) (Fin.cases (choice j) (fun n => Fin.elim0 n))))
    (Fin.cases (choice a) (Fin.cases (choice k) (Fin.cases (choice l) (fun n => Fin.elim0 n))))
    (Fin.cases (choice (same a)) (Fin.cases (choice e) (Fin.cases (choice s) (fun n => Fin.elim0 n))))⟩
theorem funTy (a : Ty R Γ A) (d : Ty R Γ Y) : Ty R Γ (arr A Y) :=
  g.form (.pi ..) (Fin.cases a (Fin.cases (g.wk a d) (fun n => Fin.elim0 n)))
theorem eval (a : Ty R Γ A) (d : Ty R Γ Y) (h : M R Γ f (arr A Y)) (i : M R Γ x A) :
    M R Γ (ev A Y f x) Y := by
  have r := g.form (.app A (up 1 Y) f x) (Fin.cases a (Fin.cases (g.wk a d)
    (Fin.cases h (Fin.cases i (fun n => Fin.elim0 n)))))
  change M R Γ _ (inst (up 1 Y) [x]) at r
  rwa [cancelUp] at r
theorem slotT (a : Ty R Γ A) (i : M R Γ x A) :
    Ty R (A :: Γ) (ident (up 1 A) (up 1 x) (var 0)) :=
  (g.ext a).ids (g.wk a a) (g.wm a i) (g.vz a)
theorem jc (a : Ty R Γ A) (i : M R Γ x A) : Context R (JCtx Γ A x) :=
  (g.ext a).ext (g.slotT a i)
theorem ly (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) :
    Ty R (JCtx Γ A x) (up 2 Y) := by
  rw [upMore 1]; exact (g.ext a).wk (g.slotT a i) (g.wk a d)
theorem lm (a : Ty R Γ A) (i : M R Γ x A) (d : M R Γ t Y) :
    M R (JCtx Γ A x) (up 2 t) (up 2 Y) := by
  rw [upMore 1,upMore 1]; exact (g.ext a).wm (g.slotT a i) (g.wm a d)
theorem endT (a : Ty R Γ A) (i : M R Γ x A) : M R (JCtx Γ A x) (var 1) (up 2 A) :=
  ⟨.lookup (choice (g.jc a i).ok) rfl⟩
theorem edgeT (a : Ty R Γ A) (i : M R Γ x A) :
    M R (JCtx Γ A x) (var 0) (ident (up 2 A) (up 2 x) (var 1)) := by
  rw [upMore 1,upMore 1]; exact (g.ext a).vz (g.slotT a i)
theorem J (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R (JCtx Γ A x) D)
    (r : M R Γ t (inst D [refl A x,x])) (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    M R Γ (based A x D t y p) (inst D [p,y]) :=
  g.form (.based ..) (Fin.cases a (Fin.cases i (Fin.cases d (Fin.cases r
    (Fin.cases j (Fin.cases k (fun n => Fin.elim0 n)))))))
theorem beta (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R (JCtx Γ A x) D)
    (r : M R Γ t (inst D [refl A x,x])) :
    E R Γ (based A x D t x (refl A x)) t (inst D [refl A x,x]) :=
  ⟨.compute (g.inc.2.1 _) (.basedRefl A x D t) (choice g.ok)
    (Fin.cases (choice a) (Fin.cases (choice i) (Fin.cases (choice d)
      (Fin.cases (choice r) (fun n => Fin.elim0 n)))))⟩
end Context

def start (A Y x y p u v : Expr) :=
  ident Y (tr A (up 1 Y) x y p u) v
def identityMap (D : Expr) := lam D (up 1 D) (var 0)
def back (A Y x y p u v : Expr) :=
  based A x (arr (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v))
    (up 2 (ident Y u v))) (identityMap (ident Y u v)) y p
def undo (A Y x y p u v q : Expr) :=
  ev (start A Y x y p u v) (ident Y u v) (back A Y x y p u v) q
def dep (A Y f x y p : Expr) := apd A (up 1 Y) f x y p
theorem subArr (σ : Nat → Expr) (A Y : Expr) :
    subst σ (arr A Y) = arr (subst σ A) (subst σ Y) := by
  simp only [arr,pi,subst,comm01]
theorem subStart (σ : Nat → Expr) (A Y x y p u v : Expr) :
    subst σ (start A Y x y p u v) =
      start (subst σ A) (subst σ Y) (subst σ x) (subst σ y) (subst σ p)
        (subst σ u) (subst σ v) := by simp only [start,subId,subtr,comm01]
theorem subBack (σ : Nat → Expr) (A Y x y p u v : Expr) :
    subst σ (back A Y x y p u v) =
      back (subst σ A) (subst σ Y) (subst σ x) (subst σ y) (subst σ p)
        (subst σ u) (subst σ v) := by
  simp only [back,based,identityMap,lam,subst,subArr,subStart,subId,comm02,comm01,liftZero,liftSucc]
  rfl
theorem subUndo (σ : Nat → Expr) (A Y x y p u v q : Expr) :
    subst σ (undo A Y x y p u v q) =
      undo (subst σ A) (subst σ Y) (subst σ x) (subst σ y) (subst σ p)
        (subst σ u) (subst σ v) (subst σ q) := by
  simp only [undo,subEv,subStart,subBack,subId]
theorem subDep (σ : Nat → Expr) (A Y f x y p : Expr) :
    subst σ (dep A Y f x y p) =
      dep (subst σ A) (subst σ Y) (subst σ f) (subst σ x) (subst σ y) (subst σ p) := by
  simp only [dep,subApd,comm01]
theorem upArr (A Y : Expr) : up 2 (arr A Y) = arr (up 2 A) (up 2 Y) := by
  simp only [arr,pi,up,rename,rr]; rfl
theorem depExpand (A Y f x y p : Expr) : dep A Y f x y p =
    based A x (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0)
      (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1)))
      (refl Y (ev A Y f x)) y p := by
  have h : under 1 2 (up 1 Y) = up 1 (up 2 Y) := by
    simp only [under,up,rr]; rfl
  unfold dep apd apdMotive
  rw [h,cancelUp,cancelUp]; rfl

namespace Context
variable (g : Context R Γ)
include g
theorem appEq {B Z f' x' : Expr} (a : Ty R Γ A) (d : Ty R Γ Y)
    (a' : Ty R Γ B) (d' : Ty R Γ Z) (h : M R Γ f (arr A Y)) (h' : M R Γ f' (arr B Z))
    (i : M R Γ x A) (i' : M R Γ x' B) (ex : E R Γ x x' A) (ea : EqT R Γ A B)
    (ed : EqT R (A :: Γ) (up 1 Y) (up 1 Z)) (ef : E R Γ f f' (arr A Y)) :
    E R Γ (ev A Y f x) (ev B Z f' x') Y := by
  have e := Deriv.congr (g.inc.1 _) (.app A (up 1 Y) f x) (.app B (up 1 Z) f' x')
    rfl (choice g.ok)
    (Fin.cases (choice a) (Fin.cases (choice (g.wk a d)) (Fin.cases (choice h)
      (Fin.cases (choice i) (fun n => Fin.elim0 n)))))
    (Fin.cases (choice a') (Fin.cases (choice (g.wk a' d')) (Fin.cases (choice h')
      (Fin.cases (choice i') (fun n => Fin.elim0 n)))))
    (Fin.cases (choice ea) (Fin.cases (choice ed) (Fin.cases (choice ef)
      (Fin.cases (choice ex) (fun n => Fin.elim0 n)))))
  rw [cancelUp] at e
  exact ⟨e⟩
theorem idMap (a : Ty R Γ A) : M R Γ (identityMap A) (arr A A) :=
  g.form (.lam ..) (Fin.cases a (Fin.cases (g.wk a a) (Fin.cases (g.vz a) (fun n => Fin.elim0 n))))
theorem idBeta (a : Ty R Γ A) (i : M R Γ x A) : E R Γ (ev A A (identityMap A) x) x A := by
  have e := Deriv.compute (g.inc.2.1 _) (.beta A (up 1 A) (var 0) x) (choice g.ok)
    (Fin.cases (choice a) (Fin.cases (choice (g.wk a a)) (Fin.cases (choice (g.vz a))
      (Fin.cases (choice i) (fun n => Fin.elim0 n)))))
  rw [cancelUp] at e
  exact ⟨e⟩
theorem arrEq {B : Expr} (a : Ty R Γ A) (a' : Ty R Γ B) (d : Ty R Γ Y)
    (e : EqT R Γ A B) : EqT R Γ (arr A Y) (arr B Y) :=
  ⟨.congr (g.inc.1 _) (.pi A (up 1 Y)) (.pi B (up 1 Y)) rfl (choice g.ok)
    (Fin.cases (choice a) (Fin.cases (choice (g.wk a d)) (fun n => Fin.elim0 n)))
    (Fin.cases (choice a') (Fin.cases (choice (g.wk a' d)) (fun n => Fin.elim0 n)))
    (Fin.cases (choice e) (Fin.cases (choice (same (g.wk a d))) (fun n => Fin.elim0 n)))⟩
theorem transpT (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y) 
    (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    M R Γ (tr A (up 1 Y) x y p u) Y := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have U := g.lm a i s
  have H : Ty R (JCtx Γ A x) (up 2 Y) := D
  have I : M R Γ u (inst (up 2 Y) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    exact s
  have L := g.J a i H I j k
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  simpa only [tr,upMore 1] using L
theorem transpBeta (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y) 
     :
    E R Γ (tr A (up 1 Y) x x (refl A x) u) u Y := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have U := g.lm a i s
  have H : Ty R (JCtx Γ A x) (up 2 Y) := D
  have I : M R Γ u (inst (up 2 Y) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    exact s
  have L := g.beta a i H I
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  simpa only [tr,upMore 1] using L
theorem st (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y)
    (t : M R Γ v Y) (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    Ty R Γ (start A Y x y p u v) := g.ids d (g.transpT a i d s j k) t
theorem stEq (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y)
    (t : M R Γ v Y) : EqT R Γ (start A Y x x (refl A x) u v) (ident Y u v) :=
  g.idEq d (g.transpT a i d s i (g.rfT a i)) t s t (g.transpBeta a i d s) (same t)
theorem corrT (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y) (t : M R Γ v Y) (r : M R Γ q (ident Y u v)) 
    (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    M R Γ (corrected A Y x y p u v q) (start A Y x y p u v) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have U := g.lm a i s
  have V := g.lm a i t
  have H : Ty R (JCtx Γ A x) (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) := c.st l m D U V n e
  have I : M R Γ q (inst (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    exact cv r (rev (g.stEq a i d s t))
  have L := g.J a i H I j k
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  exact L
theorem corrBeta (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y) (t : M R Γ v Y) (r : M R Γ q (ident Y u v)) 
     :
    E R Γ (corrected A Y x x (refl A x) u v q) q (start A Y x x (refl A x) u v) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have U := g.lm a i s
  have V := g.lm a i t
  have H : Ty R (JCtx Γ A x) (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) := c.st l m D U V n e
  have I : M R Γ q (inst (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    exact cv r (rev (g.stEq a i d s t))
  have L := g.beta a i H I
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  exact L
theorem backT (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y) (t : M R Γ v Y) 
    (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    M R Γ (back A Y x y p u v) (arr (start A Y x y p u v) (ident Y u v)) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have U := g.lm a i s
  have V := g.lm a i t
  have H : Ty R (JCtx Γ A x) (arr (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) (up 2 (ident Y u v))) := c.funTy (c.st l m D U V n e) (g.ly a i (g.ids d s t))
  have I : M R Γ (identityMap (ident Y u v)) (inst (arr (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) (up 2 (ident Y u v))) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    have B := g.ids d s t
    exact cv (g.idMap B) (g.arrEq B (g.st a i d s t i (g.rfT a i)) B (rev (g.stEq a i d s t)))
  have L := g.J a i H I j k
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  exact L
theorem backBeta (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y) (t : M R Γ v Y) 
     :
    E R Γ (back A Y x x (refl A x) u v) (identityMap (ident Y u v)) (arr (start A Y x x (refl A x) u v) (ident Y u v)) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have U := g.lm a i s
  have V := g.lm a i t
  have H : Ty R (JCtx Γ A x) (arr (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) (up 2 (ident Y u v))) := c.funTy (c.st l m D U V n e) (g.ly a i (g.ids d s t))
  have I : M R Γ (identityMap (ident Y u v)) (inst (arr (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (up 2 u) (up 2 v)) (up 2 (ident Y u v))) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    have B := g.ids d s t
    exact cv (g.idMap B) (g.arrEq B (g.st a i d s t i (g.rfT a i)) B (rev (g.stEq a i d s t)))
  have L := g.beta a i H I
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  exact L
theorem actT (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (h : M R Γ f (arr A Y)) 
    (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    M R Γ (ap A Y f x y p) (ident Y (ev A Y f x) (ev A Y f y)) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have F := g.lm a i h
  rw [upArr] at F
  have U := c.eval l D F m
  have V := c.eval l D F n
  have H : Ty R (JCtx Γ A x) (ident (up 2 Y) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) := c.ids D U V
  have I : M R Γ (refl Y (ev A Y f x)) (inst (ident (up 2 Y) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    exact g.rfT d (g.eval a d h i)
  have L := g.J a i H I j k
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  simpa only [ap,upEv] using L
theorem actBeta (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (h : M R Γ f (arr A Y)) 
     :
    E R Γ (ap A Y f x x (refl A x)) (refl Y (ev A Y f x)) (ident Y (ev A Y f x) (ev A Y f x)) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have F := g.lm a i h
  rw [upArr] at F
  have U := c.eval l D F m
  have V := c.eval l D F n
  have H : Ty R (JCtx Γ A x) (ident (up 2 Y) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) := c.ids D U V
  have I : M R Γ (refl Y (ev A Y f x)) (inst (ident (up 2 Y) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    exact g.rfT d (g.eval a d h i)
  have L := g.beta a i H I
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  simpa only [ap,upEv] using L
theorem depT (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (h : M R Γ f (arr A Y)) 
    (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    M R Γ (dep A Y f x y p) (start A Y x y p (ev A Y f x) (ev A Y f y)) := by
  rw [depExpand]
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have F := g.lm a i h
  rw [upArr] at F
  have U := c.eval l D F m
  have V := c.eval l D F n
  have H : Ty R (JCtx Γ A x) (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) := c.st l m D U V n e
  have I : M R Γ (refl Y (ev A Y f x)) (inst (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    have X := g.eval a d h i
    exact cv (g.rfT d X) (rev (g.stEq a i d X X))
  have L := g.J a i H I j k
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  exact L
theorem depBeta (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (h : M R Γ f (arr A Y)) 
     :
    E R Γ (dep A Y f x x (refl A x)) (refl Y (ev A Y f x)) (start A Y x x (refl A x) (ev A Y f x) (ev A Y f x)) := by
  rw [depExpand]
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have F := g.lm a i h
  rw [upArr] at F
  have U := c.eval l D F m
  have V := c.eval l D F n
  have H : Ty R (JCtx Γ A x) (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) := c.st l m D U V n e
  have I : M R Γ (refl Y (ev A Y f x)) (inst (start (up 2 A) (up 2 Y) (up 2 x) (var 1) (var 0) (ev (up 2 A) (up 2 Y) (up 2 f) (up 2 x)) (ev (up 2 A) (up 2 Y) (up 2 f) (var 1))) [refl A x,x]) := by
    simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1]
    have X := g.eval a d h i
    exact cv (g.rfT d X) (rev (g.stEq a i d X X))
  have L := g.beta a i H I
  simp only [inst,subId,subArr,subEv,subStart,subUndo,subDep,subap,subCorr,sub2,subVar,env0,env1] at L
  exact L

theorem undoT (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y)
    (t : M R Γ v Y) (j : M R Γ y A) (k : M R Γ p (ident A x y))
    (r : M R Γ q (start A Y x y p u v)) :
    M R Γ (undo A Y x y p u v q) (ident Y u v) :=
  g.eval (g.st a i d s t j k) (g.ids d s t) (g.backT a i d s t j k) r

theorem undoBeta (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y) (s : M R Γ u Y)
    (t : M R Γ v Y) (r : M R Γ q (start A Y x x (refl A x) u v))
    (h : M R Γ w (ident Y u v)) (e : E R Γ q w (start A Y x x (refl A x) u v)) :
    E R Γ (undo A Y x x (refl A x) u v q) w (ident Y u v) := by
  have B := g.ids d s t
  have C := g.st a i d s t i (g.rfT a i)
  have l := g.appEq C B B B (g.backT a i d s t i (g.rfT a i)) (g.idMap B)
    r h e (g.stEq a i d s t) (same (g.wk C B)) (g.backBeta a i d s t)
  exact ⟨.transitive (choice l) (choice (g.idBeta B h))⟩

theorem witness (a : Ty R Γ A) (i : M R Γ x A) (j : M R Γ y A) (e : E R Γ x y A) :
    M R Γ (refl A x) (ident A x y) :=
  cv (g.rfT a i) (g.idEq a i i i j (same i) e)
theorem joinPaths (a : Ty R Γ A) (i : M R Γ x A) (j : M R Γ y A) (l : M R Γ z A)
    (k : M R Γ p (ident A x y)) (r : M R Γ q (ident A y z)) :
    M R Γ (cat A x y z p q) (ident A x z) := by
  have H := (g.jc a j).ids (g.ly a j a) (g.lm a j i) (g.endT a j)
  have I : M R Γ p (inst (ident (up 2 A) (up 2 x) (var 1)) [refl A y,y]) := by
    simpa only [inst,subId,sub2,subVar,env1] using k
  have L := g.J a j H I l r
  simp only [inst,subId,sub2,subVar,env1] at L
  exact L

/-- The inverse correction takes the induction input back to the given path. -/
theorem retract (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y)
    (s : M R Γ u Y) (t : M R Γ v Y) (r : M R Γ q (ident Y u v))
    (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    ∃ w, M R Γ w (ident (ident Y u v) (undo A Y x y p u v (corrected A Y x y p u v q)) q) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have U := g.lm a i s
  have V := g.lm a i t
  have Q := g.lm a i r
  rw [upId] at Q
  have H := c.ids (c.ids D U V)
    (c.undoT l m D U V n e (c.corrT l m D U V Q n e)) Q
  have h := g.rfT a i
  have C := g.corrT a i d s t r i h
  have I := g.witness (g.ids d s t) (g.undoT a i d s t i h C) r
    (g.undoBeta a i d s t C r (g.corrBeta a i d s t r))
  have L := g.J a i H (t := refl (ident Y u v)
    (undo A Y x x (refl A x) u v (corrected A Y x x (refl A x) u v q)))
    (by simp only [inst,subId,subUndo,subCorr,sub2,subVar,env0,env1]; exact I) j k
  simp only [inst,subId,subUndo,subCorr,sub2,subVar,env0,env1] at L
  exact ⟨_,L⟩

/-- Comparing ordinary and corrected dependent action by J. -/
theorem comparison (a : Ty R Γ A) (i : M R Γ x A) (d : Ty R Γ Y)
    (h : M R Γ f (arr A Y)) (j : M R Γ y A) (k : M R Γ p (ident A x y)) :
    ∃ w, M R Γ w (ident (ident Y (ev A Y f x) (ev A Y f y)) (ap A Y f x y p)
      (undo A Y x y p (ev A Y f x) (ev A Y f y) (dep A Y f x y p))) := by
  have c := g.jc a i
  have l := g.ly a i a
  have m := g.lm a i i
  have n := g.endT a i
  have e := g.edgeT a i
  have D := g.ly a i d
  have F := g.lm a i h
  rw [upArr] at F
  have U := c.eval l D F m
  have V := c.eval l D F n
  have H := c.ids (c.ids D U V) (c.actT l m D F n e)
    (c.undoT l m D U V n e (c.depT l m D F n e))
  have X := g.eval a d h i
  have r := g.rfT a i
  have C := g.depT a i d h i r
  have B := g.undoBeta a i d X X C (g.rfT d X) (g.depBeta a i d h)
  have I := g.witness (g.ids d X X) (g.actT a i d h i r)
    (g.undoT a i d X X i r C)
    ⟨.transitive (choice (g.actBeta a i d h)) (.symmetric (choice B))⟩
  have L := g.J a i H (t := refl (ident Y (ev A Y f x) (ev A Y f x))
    (ap A Y f x x (refl A x)))
    (by simp only [inst,subId,subUndo,subDep,subap,subEv,sub2,subVar,env0,env1]; exact I) j k
  simp only [inst,subId,subUndo,subDep,subap,subEv,sub2,subVar,env0,env1] at L
  exact ⟨_,L⟩

theorem weakEq (a : Ty R Γ A) (h : EqT R Γ x y) :
    EqT R (A :: Γ) (up 1 x) (up 1 y) := by
  let σ := fun i => var (i+1)
  have v := (g.ext a).ok
  have L : ∀ i : Fin Γ.length,
      Provable R (tm (A :: Γ) (σ i.val) (subst σ (up (i.val+1) Γ[i]))) := by
    intro i
    unfold σ
    rw [shiftVar,← upMore]
    exact ⟨.lookup (choice v) (by simp)⟩
  have e := add g.inc (.reindexEq Γ (A :: Γ) σ x y none)
    (Fin.cases g.ok (Fin.cases v (Fin.cases h (by
      intro n
      simp only [List.cons_append,List.nil_append,LiftT.getElem_fin,Fin.val_succ,List.getElem_cons_succ,List.getElem_map]
      apply L))))
  unfold σ at e
  rw [shiftVar,shiftVar] at e
  exact e

theorem replaceM (a : Ty R Γ A) (i : M R Γ x A) (j : M R Γ y A) (e : E R Γ x y A)
    (h : M R (A :: Γ) t D) : E R Γ (inst t [x]) (inst t [y]) (inst D [x]) :=
  add g.inc (.replace Γ A x y t (some D)) (Fin.cases g.ok (Fin.cases a
    (Fin.cases i (Fin.cases j (Fin.cases e (Fin.cases h (fun n => Fin.elim0 n)))))))

/-- Change the point parameter of the inverse correction by judgmental equality. -/
theorem diagonal (a : Ty R Γ A) (i : M R Γ x A) (k : M R Γ p (ident A x x))
    (d : Ty R Γ Y) (s : M R Γ u Y) (t : M R Γ v Y) (e : E R Γ u v Y)
    (r : M R Γ q (start A Y x x p u u)) :
    M R Γ q (start A Y x x p v v) ∧
    E R Γ (undo A Y x x p u u q) (undo A Y x x p v v q) (ident Y u u) := by
  have c := g.ext d
  have l := g.wk d a
  have m := g.wm d i
  have D := g.wk d d
  have z := g.vz d
  have P := g.wm d k
  rw [upId] at P
  have T := g.replaceM d s t e (c.transpT l m D z m P)
  have B := g.replaceM d s t e (c.backT l m D z z m P)
  simp only [inst,subtr,comm01,subVar,env0,envUp,envNil,upZero] at T
  simp only [inst,subBack,subArr,subStart,subId,subVar,env0,envUp,envNil,upZero] at B
  have C := g.st a i d s s i k
  have C' := g.st a i d t t i k
  have H : EqT R Γ (start A Y x x p u u) (start A Y x x p v v) :=
    g.idEq d (g.transpT a i d s i k) s (g.transpT a i d t i k) t T e
  have h := cv r H
  exact ⟨h, g.appEq C (g.ids d s s) C' (g.ids d t t) (g.backT a i d s s i k)
    (g.backT a i d t t i k) r h (same r) H (g.weakEq C (g.idEq d s s t t e e)) B⟩
end Context

theorem generators (h : Includes R) (v : Provable R (valid Γ)) :
    M R Γ code univ ∧ Ty R Γ S ∧ M R Γ b S ∧ M R Γ loop (ident S b b) := by
  have m := add h (.small Γ) (Fin.cases v (fun n => Fin.elim0 n))
  exact ⟨m, (Context.mk h v).form (.el code) (Fin.cases m (fun n => Fin.elim0 n)),
    add h (.point Γ) (Fin.cases v (fun n => Fin.elim0 n)),
    add h (.edge Γ) (Fin.cases v (fun n => Fin.elim0 n))⟩

theorem recursion : Expected.recursion := by
  intro R h Γ Y d p v D s r
  let g : Context R Γ := ⟨h,v⟩
  obtain ⟨_,a,i,k⟩ := generators h v
  let q := corrected S Y b b loop d d p
  have Q : M R Γ q (start S Y b b loop d d) := g.corrT a i D s s r i k
  have O : over (up 1 Y) d = start S Y b b loop d d := by
    unfold over; rw [cancelUp]; rfl
  obtain ⟨F,H,L⟩ := inductionRule h (Γ := Γ) (D := up 1 Y) (d := d) (q := q)
    v (g.wk a D) (by rwa [cancelUp]) (by rwa [O])
  let f := recursor Y d p
  change M R Γ f (arr S Y) at F
  change E R Γ (ev S Y f b) d (inst (up 1 Y) [b]) at H
  rw [cancelUp] at H
  refine ⟨F,H,?_⟩
  unfold loopType at L
  rw [O] at L
  change M R Γ _ (ident (start S Y b b loop d d) (dep S Y f b b loop) q) at L
  have X := g.eval a D F i
  have A := g.actT a i D F i k
  have P := g.depT a i D F i k
  obtain ⟨P',U⟩ := g.diagonal a i k D X s H P
  have B := g.ids D s s
  have C := g.st a i D s s i k
  have e := g.idEq D X X s s H H
  have A' := cv A e
  have W := g.undoT a i D X X i k P
  have W' := g.undoT a i D s s i k P'
  have Z := g.undoT a i D s s i k Q
  obtain ⟨w,hw⟩ := g.comparison a i D F i k
  have first := cv hw (g.idEq (g.ids D X X) A W A
    (cv W' (rev e)) (same A) U)
  have first' : M R Γ w (ident (ident Y d d) (ap S Y f b b loop)
      (undo S Y b b loop d d (dep S Y f b b loop))) := by
    have eq := Deriv.congr (h.1 _)
      (.ident (ident Y (ev S Y f b) (ev S Y f b)) (ap S Y f b b loop)
        (undo S Y b b loop d d (dep S Y f b b loop)))
      (.ident (ident Y d d) (ap S Y f b b loop)
        (undo S Y b b loop d d (dep S Y f b b loop))) rfl (choice v)
      (Fin.cases (choice (g.ids D X X)) (Fin.cases (choice A)
        (Fin.cases (choice (cv W' (rev e))) (fun n => Fin.elim0 n))))
      (Fin.cases (choice B) (Fin.cases (choice A') (Fin.cases (choice W') (fun n => Fin.elim0 n))))
      (Fin.cases (choice e) (Fin.cases (choice (same A))
        (Fin.cases (choice (same (cv W' (rev e)))) (fun n => Fin.elim0 n))))
    exact cv first ⟨eq⟩
  have mid := g.actT C P' B (g.backT a i D s s i k) Q L
  obtain ⟨_,last⟩ := g.retract a i D s s r i k
  exact ⟨_,g.joinPaths B A' Z r (g.joinPaths B A' W' Z first' mid) last⟩

end PC2D1.FND04.TheoryT.CircleRules
