import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PathOps
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C04_02
namespace PC2D1.FND04.TheoryT.PathOps
open Judgment Expr Syntax LiftT C04_01 C04_02
open Classical (choice)
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem weakenRules : Expected.weakenRules := by
  intro R f c j h
  obtain ⟨d⟩ := h
  apply Nonempty.intro
  induction d with
  | empty => exact .empty
  | extend _ _ i k => exact .extend i k
  | lookup _ h i => exact .lookup i h
  | form _ a _ _ i k => exact .form (f _) a i k
  | compute _ a _ _ i k => exact .compute (c _) a i k
  | congr _ a b h _ _ _ _ i k l m => exact .congr (f _) a b h i k l m
  | reflexive _ i => exact .reflexive i
  | symmetric _ i => exact .symmetric i
  | transitive _ _ i k => exact .transitive i k
  | convert _ _ i k => exact .convert i k
  | convertEq _ _ i k => exact .convertEq i k
  | additional h => exact False.elim h

variable {Γ : Ctx} {A B D E x y z w p q r u v t a b f g k j H P Q U V : Expr}
abbrev Y (Γ : Ctx) (A : Expr) := Ty Γ A A
abbrev M (Γ : Ctx) (x A : Expr) := Tm Γ x x A

theorem ok (h : Y Γ A) : T (valid Γ) := validity (choice h.1)
theorem idT (h : Y Γ A) (i : M Γ x A) (l : M Γ y A) : Y Γ (ident A x y) :=
  relident (ok h) h i l
theorem rf (h : Y Γ A) (i : M Γ x A) : M Γ (refl A x) (ident A x x) :=
  relrefl (ok h) h i
theorem evalT (h : Y Γ A) (d : Y Γ D) (i : M Γ f (arr A D)) (l : M Γ x A) :
    M Γ (ev A D f x) D := by
  simpa only [dropUp] using! relapp (ok h) h (wk h.1 d) i l

def JCtx (Γ : Ctx) (A x : Expr) := ident (up 1 A) (up 1 x) (var 0) :: A :: Γ
theorem slot (h : Y Γ A) (i : M Γ x A) :
    Y (A :: Γ) (ident (up 1 A) (up 1 x) (var 0)) :=
  idT (wk h.1 h) (wkM h.1 i) (vz h.1)
theorem liftY (h : Y Γ A) (i : M Γ x A) (d : Y Γ D) :
    Y (JCtx Γ A x) (up 2 D) := by
  rw [upMore 1]; exact wk (slot h i).1 (wk h.1 d)
theorem liftM (h : Y Γ A) (i : M Γ x A) (d : M Γ t D) :
    M (JCtx Γ A x) (up 2 t) (up 2 D) := by
  rw [upMore 1,upMore 1]; exact wkM (slot h i).1 (wkM h.1 d)
theorem liftB (h : Y Γ A) (i : M Γ x A) (d : Y (D :: Γ) B) :
    Y (up 2 D :: JCtx Γ A x) (under 1 2 B) := by
  rw [upMore 1, underMore 1]
  exact wkB (slot h i).1 (wkB h.1 d)
theorem endpoint (h : Y Γ A) (i : M Γ x A) :
    M (JCtx Γ A x) (var 1) (up 2 A) := by
  rw [upMore 1]; exact wkM (slot h i).1 (vz h.1)
theorem edge (h : Y Γ A) (i : M Γ x A) :
    M (JCtx Γ A x) (var 0) (ident (up 2 A) (up 2 x) (var 1)) := by
  rw [upMore 1,upMore 1]; exact vz (slot h i).1

/-- Congruence in the base term and path for a fixed J motive. -/
theorem Jrel (h : Y Γ A) (i : M Γ x A) (d : Y (JCtx Γ A x) D)
    (l : Tm Γ u v (inst D [refl A x,x])) (m : M Γ y A) (n : Tm Γ p q (ident A x y)) :
    Tm Γ (based A x D u y p) (based A x D v y q) (inst D [p,y]) :=
  relbased (ok h) h i d l m n
theorem Jbeta (h : Y Γ A) (i : M Γ x A) (d : Y (JCtx Γ A x) D)
    (l : M Γ u (inst D [refl A x,x])) :
    Tm Γ (based A x D u x (refl A x)) u (inst D [refl A x,x]) :=
  computation (.basedRefl A x D u) (ok h)
    (Fin.cases h.1 (Fin.cases i.1 (Fin.cases d.1 (Fin.cases l.1 (fun i => Fin.elim0 i)))))

theorem sub2 (p y t : Expr) : subst (env 0 [p,y]) (up 2 t) = t := by
  rw [upMore 1,envUp,envUp,envNil,upZero]
theorem subEv (σ : Nat → Expr) (A D f x : Expr) :
    subst σ (ev A D f x) = ev (subst σ A) (subst σ D) (subst σ f) (subst σ x) := by
  simp only [ev,app,subst,comm01]
theorem subId (σ : Nat → Expr) (A x y : Expr) :
    subst σ (ident A x y) = ident (subst σ A) (subst σ x) (subst σ y) := rfl
theorem subVar (σ : Nat → Expr) (n : Nat) : subst σ (var n) = σ n := rfl
theorem upEv (n : Nat) (A D f x : Expr) :
    up n (ev A D f x) = ev (up n A) (up n D) (up n f) (up n x) := by
  unfold ev app up
  simp only [rename,rr]
  rfl
theorem upId (n : Nat) (A x y : Expr) :
    up n (ident A x y) = ident (up n A) (up n x) (up n y) := rfl
theorem invRel (hA : Y Γ A) (hx : M Γ x A) (hy : M Γ y A) (hp : Tm Γ p Q (ident A x y)) :
    Tm Γ (inv A x y p) (inv A x y Q) (ident A y x) := by
  have hd := idT (liftY hA hx hA) (endpoint hA hx) (liftM hA hx hx)
  have e := Jrel hA hx hd (u := refl A x) (v := refl A x) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact rf hA hx) hy hp
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem inverse : Expected.inverse := by
  intro Γ A x y p hA hx hy hp
  exact (invRel (same hA) (same hx) (same hy) (same hp)).1
theorem invBeta (hA : Y Γ A) (hx : M Γ x A) :
    Tm Γ (inv A x x (refl A x)) (refl A x) (ident A x x) := by
  have hd := idT (liftY hA hx hA) (endpoint hA hx) (liftM hA hx hx)
  have e := Jbeta hA hx hd (u := refl A x) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact rf hA hx)
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem invRefl : Expected.invRefl := by
  intro Γ A x hA hx
  exact (invBeta (same hA) (same hx)).2.2
theorem catRel (hA : Y Γ A) (hx : M Γ x A) (hy : M Γ y A) (hp : Tm Γ p P (ident A x y)) (hz : M Γ z A) (hq : Tm Γ q Q (ident A y z)) :
    Tm Γ (cat A x y z p q) (cat A x y z P Q) (ident A x z) := by
  have hd := idT (liftY hA hy hA) (liftM hA hy hx) (endpoint hA hy)
  have e := Jrel hA hy hd (u := p) (v := P) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact hp) hz hq
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem compose : Expected.compose := by
  intro Γ A x y z p q hA hx hy hz hp hq
  exact (catRel (same hA) (same hx) (same hy) (same hp) (same hz) (same hq)).1
theorem catBeta (hA : Y Γ A) (hx : M Γ x A) (hy : M Γ y A) (hp : M Γ p (ident A x y)) :
    Tm Γ (cat A x y y p (refl A y)) (p) (ident A x y) := by
  have hd := idT (liftY hA hy hA) (liftM hA hy hx) (endpoint hA hy)
  have e := Jbeta hA hy hd (u := p) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact hp)
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem catRefl : Expected.catRefl := by
  intro Γ A x y p hA hx hy hp
  exact (catBeta (same hA) (same hx) (same hy) (same hp)).2.2
theorem trRel (hA : Y Γ A) (hB : Y (A :: Γ) B) (hx : M Γ x A) (hu : Tm Γ u V (inst B [x])) (hy : M Γ y A) (hp : Tm Γ p Q (ident A x y)) :
    Tm Γ (tr A B x y p u) (tr A B x y Q V) (inst B [y]) := by
  have hd := wk (slot hA hx).1 hB
  have e := Jrel hA hx hd (u := u) (v := V) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact hu) hy hp
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem transport : Expected.transport := by
  intro Γ A B x y p u hA hB hx hy hp hu
  exact (trRel (same hA) (same hB) (same hx) (same hu) (same hy) (same hp)).1
theorem trBeta (hA : Y Γ A) (hB : Y (A :: Γ) B) (hx : M Γ x A) (hu : M Γ u (inst B [x])) :
    Tm Γ (tr A B x x (refl A x) u) (u) (inst B [x]) := by
  have hd := wk (slot hA hx).1 hB
  have e := Jbeta hA hx hd (u := u) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact hu)
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem trRefl : Expected.trRefl := by
  intro Γ A B x u hA hB hx hu
  exact (trBeta (same hA) (same hB) (same hx) (same hu)).2.2
theorem apRel (hA : Y Γ A) (hD : Y Γ D) (hf : M Γ f (arr A D)) (hx : M Γ x A) (hy : M Γ y A) (hp : Tm Γ p Q (ident A x y)) :
    Tm Γ (ap A D f x y p) (ap A D f x y Q) (ident D (ev A D f x) (ev A D f y)) := by
  have hd := idT (liftY hA hx hD) (liftM hA hx (evalT hA hD hf hx)) (evalT (liftY hA hx hA) (liftY hA hx hD) (by rw [← upArr]; exact liftM hA hx hf) (endpoint hA hx))
  have e := Jrel hA hx hd (u := refl D (ev A D f x)) (v := refl D (ev A D f x)) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact rf hD (evalT hA hD hf hx)) hy hp
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem action : Expected.action := by
  intro Γ A D f x y p hA hD hf hx hy hp
  exact (apRel (same hA) (same hD) (same hf) (same hx) (same hy) (same hp)).1
theorem apBeta (hA : Y Γ A) (hD : Y Γ D) (hf : M Γ f (arr A D)) (hx : M Γ x A) :
    Tm Γ (ap A D f x x (refl A x)) (refl D (ev A D f x)) (ident D (ev A D f x) (ev A D f x)) := by
  have hd := idT (liftY hA hx hD) (liftM hA hx (evalT hA hD hf hx)) (evalT (liftY hA hx hA) (liftY hA hx hD) (by rw [← upArr]; exact liftM hA hx hf) (endpoint hA hx))
  have e := Jbeta hA hx hd (u := refl D (ev A D f x)) (by
    simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero]
    exact rf hD (evalT hA hD hf hx))
  simp only [inst, subId, subEv, sub2, subVar, envUp, env, envNil, upZero] at e
  exact e
theorem apRefl : Expected.apRefl := by
  intro Γ A D f x hA hD hf hx
  exact (apBeta (same hA) (same hD) (same hf) (same hx)).2.2

theorem symM (h : Tm Γ x y A) : Tm Γ y x A :=
  ⟨h.2.1,h.1,⟨.symmetric (choice h.2.2)⟩⟩
theorem chain (h : Tm Γ x y A) (i : Tm Γ y z A) : Tm Γ x z A :=
  ⟨h.1,i.2.1,⟨.transitive (choice h.2.2) (choice i.2.2)⟩⟩
theorem changeM (d : Ty Γ A B) (h : Tm Γ x y A) : Tm Γ x y B :=
  ⟨castTm d h.1,castTm d h.2.1,⟨.convertEq (choice h.2.2) (choice d.2.2)⟩⟩
theorem via (h : Y Γ A) (l : Tm Γ x y A) (r : Tm Γ z w A)
    (b : Holds Γ (ident A y w)) : Holds Γ (ident A x z) := by
  obtain ⟨t,ht⟩ := b
  exact ⟨t,backTm (relident (ok h) h l r) ht⟩
theorem path (h : Y Γ A) (l : Tm Γ x y A) : Holds Γ (ident A x y) :=
  via h l (same l.2.1) ⟨_,(rf h (same l.2.1)).1⟩
/-- Based induction for an inhabited object type in the two-slot context. -/
theorem Jholds (h : Y Γ A) (i : M Γ x A) (m : M Γ y A) (n : M Γ p (ident A x y))
    (d : Y (JCtx Γ A x) D) (l : Holds Γ (inst D [refl A x,x])) :
    Holds Γ (inst D [p,y]) := by
  obtain ⟨t,ht⟩ := l
  exact ⟨_,(Jrel h i d (same ht) m n).1⟩

theorem subInst (σ : Nat → Expr) (B x : Expr) :
    subst σ (inst B [x]) = inst (subst (liftSub σ) B) [subst σ x] := exchangeAux σ B [x]
theorem subB (p y B : Expr) : subst (liftSub (env 0 [p,y])) (under 1 2 B) = B := by
  unfold under
  rw [sr]
  have h : (fun i => liftSub (env 0 [p,y]) (Nat.repeat liftRen 1 (· + 2) i)) = var := by
    funext i; cases i <;> rfl
  rw [h,varSub]
theorem upInst (B x : Expr) : up 2 (inst B [x]) = inst (under 1 2 B) [up 2 x] := by
  rw [upMore 1, upMore 1 x, underMore 1]
  have h (B x : Expr) : up 1 (inst B [x]) = inst (under 1 1 B) [up 1 x] := by
    rw [← shiftVar, exchangeAux]
    simp only [List.length_cons,List.length_nil,shiftUnder,List.map,shiftVar]
  rw [h,h]
theorem subinv (σ : Nat → Expr) (A x y p : Expr) :
    subst σ (inv A x y p) = inv (subst σ A) (subst σ x) (subst σ y) (subst σ p) := by
  simp only [inv, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subcat (σ : Nat → Expr) (A x y z p q : Expr) :
    subst σ (cat A x y z p q) = cat (subst σ A) (subst σ x) (subst σ y) (subst σ z) (subst σ p) (subst σ q) := by
  simp only [cat, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subtr (σ : Nat → Expr) (A B x y p u : Expr) :
    subst σ (tr A B x y p u) = tr (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ y) (subst σ p) (subst σ u) := by
  simp only [tr, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subap (σ : Nat → Expr) (A D f x y p : Expr) :
    subst σ (ap A D f x y p) = ap (subst σ A) (subst σ D) (subst σ f) (subst σ x) (subst σ y) (subst σ p) := by
  simp only [ap, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subrefl (σ : Nat → Expr) (A x : Expr) :
    subst σ (refl A x) = refl (subst σ A) (subst σ x) := by
  simp only [refl, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subapp (σ : Nat → Expr) (A B f x : Expr) :
    subst σ (app A B f x) = app (subst σ A) (subst (liftSub σ) B) (subst σ f) (subst σ x) := by
  simp only [app, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subcomp (σ : Nat → Expr) (A D E f g : Expr) :
    subst σ (comp A D E f g) = comp (subst σ A) (subst σ D) (subst σ E) (subst σ f) (subst σ g) := by
  simp only [comp, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subfib (σ : Nat → Expr) (A D f b : Expr) :
    subst (liftSub σ) (fib A D f b) = fib (subst σ A) (subst σ D) (subst σ f) (subst σ b) := by
  simp only [fib, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem subhom (σ : Nat → Expr) (A D f g : Expr) :
    subst (liftSub σ) (hom A D f g) = hom (subst σ A) (subst σ D) (subst σ f) (subst σ g) := by
  simp only [hom, based, lam, app, subId, subEv, refl, subst, comm01, comm02, liftSucc, liftZero]
  <;> rfl
theorem env0 (x : Expr) (xs : List Expr) : env 0 (x :: xs) 0 = x := rfl
theorem env1 (x y : Expr) : env 0 [x,y] 1 = y := rfl
theorem instEv (A D f x : Expr) :
    inst (ev (up 1 A) (up 1 D) (up 1 f) (var 0)) [x] = ev A D f x := by
  simp only [inst,subEv,envUp,envNil,upZero,subVar,env0]
theorem famEval (A D f b x : Expr) :
    inst (fib A D f b) [x] = ident D (ev A D f x) b := by
  simp only [fib,inst,subId,subEv,envUp,envNil,upZero,subVar,env0]
theorem homEval (A D f g x : Expr) :
    inst (hom A D f g) [x] = ident D (ev A D f x) (ev A D g x) := by
  simp only [hom,inst,subId,subEv,envUp,envNil,upZero,subVar,env0]
theorem evFresh (h : Y Γ A) (d : Y Γ D) (i : M Γ f (arr A D)) :
    M (A :: Γ) (ev (up 1 A) (up 1 D) (up 1 f) (var 0)) (up 1 D) :=
  evalT (wk h.1 h) (wk h.1 d) (by rw [← upArr]; exact wkM h.1 i) (vz h.1)
theorem famT (h : Y Γ A) (d : Y Γ D) (i : M Γ f (arr A D)) (l : M Γ b D) :
    Y (A :: Γ) (fib A D f b) :=
  idT (wk h.1 d) (evFresh h d i) (wkM h.1 l)
theorem homT (h : Y Γ A) (d : Y Γ D) (i : M Γ f (arr A D)) (l : M Γ g (arr A D))
    (m : M Γ H (pi A (hom A D f g))) (n : M Γ x A) :
    M Γ (app A (hom A D f g) H x) (ident D (ev A D f x) (ev A D g x)) := by
  rw [← homEval]
  exact relapp (ok h) h (idT (wk h.1 d) (evFresh h d i) (evFresh h d l)) m n
theorem bodyT (h : Y Γ A) (d : Y Γ D) (e : Y Γ E) (i : M Γ f (arr A D)) (l : M Γ k (arr D E)) :
    M (A :: Γ) (ev (up 1 D) (up 1 E) (up 1 k)
    (ev (up 1 A) (up 1 D) (up 1 f) (var 0))) (up 1 E) :=
  evalT (wk h.1 d) (wk h.1 e) (by rw [← upArr]; exact wkM h.1 l) (evFresh h d i)
theorem compT (h : Y Γ A) (d : Y Γ D) (e : Y Γ E) (i : M Γ f (arr A D)) (l : M Γ k (arr D E)) :
    M Γ (comp A D E f k) (arr A E) :=
  rellam (ok h) h (wk h.1 e) (bodyT h d e i l)
theorem compBeta (h : Y Γ A) (d : Y Γ D) (e : Y Γ E) (i : M Γ f (arr A D)) (l : M Γ k (arr D E))
    (m : M Γ x A) : Tm Γ (ev A E (comp A D E f k) x) (ev D E k (ev A D f x)) E := by
  have z := computation (.beta A (up 1 E) (ev (up 1 D) (up 1 E) (up 1 k)
    (ev (up 1 A) (up 1 D) (up 1 f) (var 0))) x) (ok h)
    (Fin.cases h.1 (Fin.cases (wk h.1 e).1 (Fin.cases (bodyT h d e i l).1
      (Fin.cases m.1 (fun i => Fin.elim0 i)))))
  simp only [inst,subEv,envUp,envNil,upZero,subVar,env0] at z
  exact z
theorem upPi (n : Nat) (A B : Expr) : up n (pi A B) = pi (up n A) (under 1 n B) := rfl
theorem upHom (A D f g : Expr) : under 1 2 (hom A D f g) =
    hom (up 2 A) (up 2 D) (up 2 f) (up 2 g) := by
  have e (A : Expr) : under 1 2 (up 1 A) = up 1 (up 2 A) := by
    unfold under up
    rw [rr,rr]; rfl
  have a (f : Expr) : under 1 2 (ev (up 1 A) (up 1 D) (up 1 f) (var 0)) =
      ev (up 1 (up 2 A)) (up 1 (up 2 D)) (up 1 (up 2 f)) (var 0) := by
    unfold ev app under up
    simp only [rename,rr]
    rfl
  unfold hom
  change ident (under 1 2 (up 1 D)) (under 1 2 _) (under 1 2 _) = _
  rw [e, a, a]
theorem rightUnit : Expected.rightUnit := by
  intro Γ A x y p a i j l
  exact path (idT (same a) (same i) (same j)) (catBeta (same a) (same i) (same j) (same l))
theorem reversePath (h : Y Γ A) (i : M Γ x A) (j : M Γ y A)
    (l : Holds Γ (ident A x y)) : Holds Γ (ident A y x) := by
  obtain ⟨t,ht⟩ := l
  exact ⟨_,(invRel h i j (same ht)).1⟩
theorem appendPath (h : Y Γ A) (i : M Γ x A) (j : M Γ y A) (k : M Γ z A)
    (l : Holds Γ (ident A x y)) (r : Holds Γ (ident A y z)) : Holds Γ (ident A x z) := by
  obtain ⟨s,hs⟩ := l
  obtain ⟨t,ht⟩ := r
  exact ⟨_,(catRel h i j (same hs) k (same ht)).1⟩

private theorem leftUnitType : ∀ {Γ A x y p},
  Y Γ A →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  Y Γ (ident (ident A x y) (cat A x x y (refl A x) p) p) := by
  intro Γ A x y p hA hx hy hp
  exact idT (idT hA hx hy) (catRel hA hx hx (rf hA hx) hy hp) hp
theorem leftUnit : Expected.leftUnit := by
  intro Γ A x y p hA hx hy hp
  have hA := same hA
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have hd := leftUnitType
    (liftY hA hx hA)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    exact path (idT hA hx hx) (catBeta hA hx hx (rf hA hx)))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem leftInvType : ∀ {Γ A x y p},
  Y Γ A →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  Y Γ (ident (ident A y y) (cat A y x y (inv A x y p) p) (refl A y)) := by
  intro Γ A x y p hA hx hy hp
  exact idT (idT hA hy hy) (catRel hA hy hx (invRel hA hx hy hp) hy hp) (rf hA hy)
theorem leftInv : Expected.leftInv := by
  intro Γ A x y p hA hx hy hp
  have hA := same hA
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have hd := leftInvType
    (liftY hA hx hA)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    exact path (idT hA hx hx) (chain (catBeta hA hx hx (invRel hA hx hx (rf hA hx))) (invBeta hA hx)))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem rightInvType : ∀ {Γ A x y p},
  Y Γ A →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  Y Γ (ident (ident A x x) (cat A x y x p (inv A x y p)) (refl A x)) := by
  intro Γ A x y p hA hx hy hp
  exact idT (idT hA hx hx) (catRel hA hx hy hp hx (invRel hA hx hy hp)) (rf hA hx)
theorem rightInv : Expected.rightInv := by
  intro Γ A x y p hA hx hy hp
  have hA := same hA
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have hd := rightInvType
    (liftY hA hx hA)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    exact path (idT hA hx hx) (chain (catRel hA hx hx (rf hA hx) hx (invBeta hA hx)) (catBeta hA hx hx (rf hA hx))))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem assocType : ∀ {Γ A x y z w p q r},
  Y Γ A →
  M Γ x (A) →
  M Γ y (A) →
  M Γ z (A) →
  M Γ w (A) →
  M Γ p (ident A x y) →
  M Γ q (ident A y z) →
  M Γ r (ident A z w) →
  Y Γ (ident (ident A x w) (cat A x z w (cat A x y z p q) r)
    (cat A x y w p (cat A y z w q r))) := by
  intro Γ A x y z w p q r hA hx hy hz hw hp hq hr
  exact idT (idT hA hx hw) (catRel hA hx hz (catRel hA hx hy hp hz hq) hw hr)
    (catRel hA hx hy hp hw (catRel hA hy hz hq hw hr))
theorem assoc : Expected.assoc := by
  intro Γ A x y z w p q r hA hx hy hz hw hp hq hr
  have hA := same hA
  have hx := same hx
  have hy := same hy
  have hz := same hz
  have hw := same hw
  have hp := same hp
  have hq := same hq
  have hr := same hr
  have hd := assocType
    (liftY hA hz hA)
    (liftM hA hz hx)
    (liftM hA hz hy)
    (liftM hA hz hz)
    (endpoint hA hz)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hz hp)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hz hq)
    (edge hA hz)
  have e := Jholds hA hz hw hr hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    exact path (idT hA hx hz) (chain (catBeta hA hx hz (catRel hA hx hy hp hz hq))
      (symM (catRel hA hx hy hp hz (catBeta hA hy hz hq)))))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem trCatType : ∀ {Γ A B x y z p q u},
  Y Γ A →
  Y (A :: Γ) B →
  M Γ x (A) →
  M Γ y (A) →
  M Γ z (A) →
  M Γ p (ident A x y) →
  M Γ q (ident A y z) →
  M Γ u (inst B [x]) →
  Y Γ (ident (inst B [z]) (tr A B x z (cat A x y z p q) u) (tr A B y z q (tr A B x y p u))) := by
  intro Γ A B x y z p q u hA hB hx hy hz hp hq hu
  exact idT (sub hB hz) (trRel hA hB hx hu hz (catRel hA hx hy hp hz hq))
    (trRel hA hB hy (trRel hA hB hx hu hy hp) hz hq)
theorem trCat : Expected.trCat := by
  intro Γ A B x y z p q u hA hB hx hy hz hp hq hu
  have hA := same hA
  have hB := same hB
  have hx := same hx
  have hy := same hy
  have hz := same hz
  have hp := same hp
  have hq := same hq
  have hu := same hu
  have hd := trCatType
    (liftY hA hy hA)
    (liftB hA hy hB)
    (liftM hA hy hx)
    (liftM hA hy hy)
    (endpoint hA hy)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hy hp)
    (edge hA hy)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hy hu)
  have e := Jholds hA hy hz hq hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    exact path (sub hB hy) (chain (trRel hA hB hx hu hy (catBeta hA hx hy hp))
      (symM (trBeta hA hB hy (trRel hA hB hx hu hy hp)))))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem trInvType : ∀ {Γ A B x y p u},
  Y Γ A →
  Y (A :: Γ) B →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  M Γ u (inst B [x]) →
  Y Γ (ident (inst B [x]) (tr A B y x (inv A x y p) (tr A B x y p u)) u) := by
  intro Γ A B x y p u hA hB hx hy hp hu
  exact idT (sub hB hx) (trRel hA hB hy (trRel hA hB hx hu hy hp) hx (invRel hA hx hy hp)) hu
theorem trInv : Expected.trInv := by
  intro Γ A B x y p u hA hB hx hy hp hu
  have hA := same hA
  have hB := same hB
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have hu := same hu
  have hd := trInvType
    (liftY hA hx hA)
    (liftB hA hx hB)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hu)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    exact path (sub hB hx) (chain (trRel hA hB hx (trBeta hA hB hx hu) hx (invBeta hA hx)) (trBeta hA hB hx hu)))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem apCatType : ∀ {Γ A D f x y z p q},
  Y Γ A →
  Y Γ D →
  M Γ f (arr A D) →
  M Γ x (A) →
  M Γ y (A) →
  M Γ z (A) →
  M Γ p (ident A x y) →
  M Γ q (ident A y z) →
  Y Γ (ident (ident D (ev A D f x) (ev A D f z)) (ap A D f x z (cat A x y z p q))
    (cat D (ev A D f x) (ev A D f y) (ev A D f z) (ap A D f x y p) (ap A D f y z q))) := by
  intro Γ A D f x y z p q hA hD hf hx hy hz hp hq
  have X := evalT hA hD hf hx
  have Yy := evalT hA hD hf hy
  have Z := evalT hA hD hf hz
  exact idT (idT hD X Z) (apRel hA hD hf hx hz (catRel hA hx hy hp hz hq))
    (catRel hD X Yy (apRel hA hD hf hx hy hp) Z (apRel hA hD hf hy hz hq))
theorem apCat : Expected.apCat := by
  intro Γ A D f x y z p q hA hD hf hx hy hz hp hq
  have hA := same hA
  have hD := same hD
  have hf := same hf
  have hx := same hx
  have hy := same hy
  have hz := same hz
  have hp := same hp
  have hq := same hq
  have hd := apCatType
    (liftY hA hy hA)
    (liftY hA hy hD)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hy hf)
    (liftM hA hy hx)
    (liftM hA hy hy)
    (endpoint hA hy)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hy hp)
    (edge hA hy)
  have e := Jholds hA hy hz hq hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    have X := evalT hA hD hf hx
    have Yy := evalT hA hD hf hy
    have F := apRel hA hD hf hx hy hp
    exact path (idT hD X Yy) (chain (apRel hA hD hf hx hy (catBeta hA hx hy hp))
      (symM (chain (catRel hD X Yy F Yy (apBeta hA hD hf hy)) (catBeta hD X Yy F)))))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem apInvType : ∀ {Γ A D f x y p},
  Y Γ A →
  Y Γ D →
  M Γ f (arr A D) →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  Y Γ (ident (ident D (ev A D f y) (ev A D f x)) (ap A D f y x (inv A x y p))
    (inv D (ev A D f x) (ev A D f y) (ap A D f x y p))) := by
  intro Γ A D f x y p hA hD hf hx hy hp
  have X := evalT hA hD hf hx
  have Yy := evalT hA hD hf hy
  exact idT (idT hD Yy X) (apRel hA hD hf hy hx (invRel hA hx hy hp))
    (invRel hD X Yy (apRel hA hD hf hx hy hp))
theorem apInv : Expected.apInv := by
  intro Γ A D f x y p hA hD hf hx hy hp
  have hA := same hA
  have hD := same hD
  have hf := same hf
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have hd := apInvType
    (liftY hA hx hA)
    (liftY hA hx hD)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hf)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    have X := evalT hA hD hf hx
    exact path (idT hD X X) (chain
      (chain (apRel hA hD hf hx hx (invBeta hA hx)) (apBeta hA hD hf hx))
      (symM (chain (invRel hD X X (apBeta hA hD hf hx)) (invBeta hD X)))))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem apCompType : ∀ {Γ A D E f k x y p},
  Y Γ A →
  Y Γ D →
  Y Γ E →
  M Γ f (arr A D) →
  M Γ k (arr D E) →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  Y Γ (ident (ident E (ev D E k (ev A D f x)) (ev D E k (ev A D f y)))
    (ap A E (comp A D E f k) x y p) (ap D E k (ev A D f x) (ev A D f y) (ap A D f x y p))) := by
  intro Γ A D E f k x y p hA hD hE hf hk hx hy hp
  have X := evalT hA hD hf hx
  have Yy := evalT hA hD hf hy
  have e := relident (ok hE) hE (compBeta hA hD hE hf hk hx) (compBeta hA hD hE hf hk hy)
  exact idT (idT hE (evalT hD hE hk X) (evalT hD hE hk Yy))
    (changeM e (apRel hA hE (compT hA hD hE hf hk) hx hy hp))
    (apRel hD hE hk X Yy (apRel hA hD hf hx hy hp))
theorem apComp : Expected.apComp := by
  intro Γ A D E f k x y p hA hD hE hf hk hx hy hp
  have hA := same hA
  have hD := same hD
  have hE := same hE
  have hf := same hf
  have hk := same hk
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have hd := apCompType
    (liftY hA hx hA)
    (liftY hA hx hD)
    (liftY hA hx hE)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hf)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hk)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    have X := evalT hA hD hf hx
    have l := compBeta hA hD hE hf hk hx
    have e := relident (ok hE) hE l l
    have Z := evalT hD hE hk X
    exact path (idT hE Z Z) (chain
      (changeM e (chain (apBeta hA hE (compT hA hD hE hf hk) hx) (relrefl (ok hE) hE l)))
      (symM (chain (apRel hD hE hk X X (apBeta hA hD hf hx)) (apBeta hD hE hk X)))))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem dependentType : ∀ {Γ A B j x y p},
  Y Γ A →
  Y (A :: Γ) B →
  M Γ j (pi A B) →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  Y Γ (ident (inst B [y]) (tr A B x y p (app A B j x)) (app A B j y)) := by
  intro Γ A B j x y p hA hB hj hx hy hp
  exact idT (sub hB hy) (trRel hA hB hx (relapp (ok hA) hA hB hj hx) hy hp)
    (relapp (ok hA) hA hB hj hy)
theorem apdInst (A B j x y p : Expr) :
    inst (apdMotive A B j x) [p,y] =
      ident (inst B [y]) (tr A B x y p (app A B j x)) (app A B j y) := by
  rw [inst]
  simp only [apdMotive,subId,subInst,subtr,subapp,subB,sub2,subVar,env0,env1]

theorem apdData (hA : Y Γ A) (hB : Y (A :: Γ) B) (hj : M Γ j (pi A B)) (hx : M Γ x A) :
    Y (JCtx Γ A x) (apdMotive A B j x) ∧
    M Γ (refl (inst B [x]) (app A B j x)) (inst (apdMotive A B j x) [refl A x,x]) := by
  constructor
  · exact dependentType (liftY hA hx hA) (liftB hA hx hB)
      (by simpa only [upPi] using! liftM hA hx hj)
      (liftM hA hx hx) (endpoint hA hx) (edge hA hx)
  · rw [apdInst]
    have d := sub hB hx
    have a := relapp (ok hA) hA hB hj hx
    exact changeM (relident (ok d) d (symM (trBeta hA hB hx a)) a) (rf d a)

theorem apdTyping : Expected.apdTyping := by
  intro Γ A B j x y p hA hB hj hx hy hp
  obtain ⟨d,b⟩ := apdData (same hA) (same hB) (same hj) (same hx)
  have e := Jrel (same hA) (same hx) d b (same hy) (same hp)
  rw [apdInst] at e
  exact e.1

theorem apdRefl : Expected.apdRefl := by
  intro Γ A B j x hA hB hj hx
  obtain ⟨d,b⟩ := apdData (same hA) (same hB) (same hj) (same hx)
  have e := Jbeta (same hA) (same hx) d b
  rw [apdInst] at e
  exact e.2.2

theorem dependent : Expected.dependent := by
  intro Γ A B j x y p hA hB hj hx hy hp
  exact ⟨_,apdTyping hA hB hj hx hy hp⟩

private theorem naturalType : ∀ {Γ A D f g H x y p},
  Y Γ A →
  Y Γ D →
  M Γ f (arr A D) →
  M Γ g (arr A D) →
  M Γ H (pi A (hom A D f g)) →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  Y Γ (ident (ident D (ev A D f x) (ev A D g y))
    (cat D (ev A D f x) (ev A D f y) (ev A D g y) (ap A D f x y p) (app A (hom A D f g) H y))
    (cat D (ev A D f x) (ev A D g x) (ev A D g y) (app A (hom A D f g) H x) (ap A D g x y p))) := by
  intro Γ A D f g H x y p hA hD hf hg hH hx hy hp
  have X := evalT hA hD hf hx
  have Yy := evalT hA hD hf hy
  have Ux := evalT hA hD hg hx
  have Uy := evalT hA hD hg hy
  exact idT (idT hD X Uy)
    (catRel hD X Yy (apRel hA hD hf hx hy hp) Uy (homT hA hD hf hg hH hy))
    (catRel hD X Ux (homT hA hD hf hg hH hx) Uy (apRel hA hD hg hx hy hp))
theorem natural : Expected.natural := by
  intro Γ A D f g H x y p hA hD hf hg hH hx hy hp
  have hA := same hA
  have hD := same hD
  have hf := same hf
  have hg := same hg
  have hH := same hH
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have hd := naturalType
    (liftY hA hx hA)
    (liftY hA hx hD)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hf)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hg)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hH)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    have X := evalT hA hD hf hx
    have Ux := evalT hA hD hg hx
    have HH := homT hA hD hf hg hH hx
    exact via (idT hD X Ux) (catRel hD X X (apBeta hA hD hf hx) Ux HH)
      (chain (catRel hD X Ux HH Ux (apBeta hA hD hg hx)) (catBeta hD X Ux HH))
      (leftUnit hD.1 X.1 Ux.1 HH.1))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

private theorem fiberTransportType : ∀ {Γ A D f b x y p a},
  Y Γ A →
  Y Γ D →
  M Γ f (arr A D) →
  M Γ b (D) →
  M Γ x (A) →
  M Γ y (A) →
  M Γ p (ident A x y) →
  M Γ a (ident D (ev A D f x) b) →
  Y Γ (ident (ident D (ev A D f y) b) (tr A (fib A D f b) x y p a)
    (cat D (ev A D f y) (ev A D f x) b (inv D (ev A D f x) (ev A D f y) (ap A D f x y p)) a)) := by
  intro Γ A D f b x y p a hA hD hf hb hx hy hp ha
  have X := evalT hA hD hf hx
  have Yy := evalT hA hD hf hy
  have r := trRel (u := a) (V := a) hA (famT hA hD hf hb) hx (by rw [famEval]; exact ha) hy hp
  rw [famEval] at r
  exact idT (idT hD Yy hb) r
    (catRel hD Yy X (invRel hD X Yy (apRel hA hD hf hx hy hp)) hb ha)
theorem fiberTransport : Expected.fiberTransport := by
  intro Γ A D f b x y p a hA hD hf hb hx hy hp ha
  have hA := same hA
  have hD := same hD
  have hf := same hf
  have hb := same hb
  have hx := same hx
  have hy := same hy
  have hp := same hp
  have ha := same ha
  have hd := fiberTransportType
    (liftY hA hx hA)
    (liftY hA hx hD)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx hf)
    (liftM hA hx hb)
    (liftM hA hx hx)
    (endpoint hA hx)
    (edge hA hx)
    (by simpa only [upId,upArr,upInst,upEv,upPi,upHom] using! liftM hA hx ha)
  have e := Jholds hA hx hy hp hd (by
    rw [inst]
    simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1]
    have X := evalT hA hD hf hx
    have r := trBeta (u := a) hA (famT hA hD hf hb) hx (by rw [famEval]; exact ha)
    rw [famEval] at r
    have l := chain (invRel hD X X (apBeta hA hD hf hx)) (invBeta hD X)
    exact via (idT hD X hb) (catRel hD X X l hb ha) r (leftUnit hD.1 X.1 hb.1 ha.1) |>
      reversePath (idT hD X hb) (catRel hD X X (same l.1) hb ha) (same r.1))
  rw [inst] at e
  simp only [subId,subEv,subInst,subinv,subcat,subtr,subap,subrefl,subapp,subcomp,subfib,subhom,subB,sub2,subVar,env0,env1] at e
  exact e

/-- Action of an open term on an identity, including an identity between paths. -/
theorem mapBody (h : Y Γ A) (d : Y Γ D) (b : M (A :: Γ) t (up 1 D))
    (i : M Γ x A) (j : M Γ y A) (l : Holds Γ (ident A x y)) :
    Holds Γ (ident D (inst t [x]) (inst t [y])) := by
  have e {a} (m : M Γ a A) : Tm Γ (ev A D (lam A (up 1 D) t) a) (inst t [a]) D := by
    have z := computation (.beta A (up 1 D) t a) (ok h)
      (Fin.cases h.1 (Fin.cases (wk h.1 d).1 (Fin.cases b.1
        (Fin.cases m.1 (fun i => Fin.elim0 i)))))
    rw [dropUp] at z
    exact z
  obtain ⟨s,hs⟩ := l
  exact via d (symM (e i)) (symM (e j))
    ⟨_,(apRel h d (rellam (ok h) h (wk h.1 d) b) i j (same hs)).1⟩

theorem mapFirst (h : Y Γ A) (i : M Γ x A) (j : M Γ y A) (k : M Γ z A)
    (a : M Γ p (ident A x y)) (b : M Γ v (ident A x y)) (c : M Γ q (ident A y z))
    (l : Holds Γ (ident (ident A x y) p v)) :
    Holds Γ (ident (ident A x z) (cat A x y z p q) (cat A x y z v q)) := by
  have s := (idT h i j).1
  have body := catRel (wk s h) (wkM s i) (wkM s j) (vz s) (wkM s k) (wkM s c)
  have e := mapBody (idT h i j) (idT h i k) body a b l
  simp only [inst,subcat,envUp,envNil,upZero,subVar,env0] at e
  exact e

theorem mapSecond (h : Y Γ A) (i : M Γ x A) (j : M Γ y A) (k : M Γ z A)
    (a : M Γ p (ident A x y)) (b : M Γ q (ident A y z)) (c : M Γ v (ident A y z))
    (l : Holds Γ (ident (ident A y z) q v)) :
    Holds Γ (ident (ident A x z) (cat A x y z p q) (cat A x y z p v)) := by
  have s := (idT h j k).1
  have body := catRel (wk s h) (wkM s i) (wkM s j) (wkM s a) (wkM s k) (vz s)
  have e := mapBody (idT h j k) (idT h i k) body b c l
  simp only [inst,subcat,envUp,envNil,upZero,subVar,env0] at e
  exact e

theorem mapTransport (h : Y Γ A) (d : Y (A :: Γ) B) (i : M Γ x A) (j : M Γ y A)
    (a : M Γ p (ident A x y)) (b : M Γ v (ident A x y)) (m : M Γ u (inst B [x]))
    (l : Holds Γ (ident (ident A x y) p v)) :
    Holds Γ (ident (inst B [y]) (tr A B x y p u) (tr A B x y v u)) := by
  have s := (idT h i j).1
  have shiftInst (B x : Expr) : up 1 (inst B [x]) = inst (under 1 1 B) [up 1 x] := by
    rw [← shiftVar, exchangeAux]
    simp only [List.length_cons,List.length_nil,shiftUnder,List.map,shiftVar]
  have m' := wkM s m
  rw [shiftInst] at m'
  have body := trRel (wk s h) (wkB s d) (wkM s i) m' (wkM s j) (vz s)
  rw [← shiftInst] at body
  have e := mapBody (idT h i j) (sub d j) body a b l
  have dropB (p B : Expr) : subst (liftSub (env 0 [p])) (under 1 1 B) = B := by
    unfold under
    rw [sr]
    have r : (fun i => liftSub (env 0 [p]) (Nat.repeat liftRen 1 (· + 1) i)) = var := by
      funext i; cases i <;> rfl
    rw [r,varSub]
  simp only [inst,subtr,envUp,envNil,upZero,subVar,env0,dropB] at e
  exact e

theorem invTr : Expected.invTr := by
  intro Γ A B x y p t h d i j a m
  have H := same h
  have D := same d
  have X := same i
  have Yy := same j
  have P := same a
  have U := same m
  have I := invRel H X Yy P
  have C := catRel H Yy X I Yy P
  have S := sub D Yy
  have L := trRel H D Yy U Yy C
  have R := trRel H D X (trRel H D Yy U X I) Yy P
  have e := trCat h d j i j I.1 a m
  exact appendPath S R L U (reversePath S L R e)
    (via S L (symM (trBeta H D Yy U))
      (mapTransport H D Yy Yy C (rf H Yy) U (leftInv h i j a)))

theorem sandwich (h : Y Γ A) (i : M Γ x A) (j : M Γ y A) (a : M Γ u A) (b : M Γ v A)
    (l : Holds Γ (ident A u x)) (r : Holds Γ (ident A v y))
    (s : Holds Γ (ident A u v)) : Holds Γ (ident A x y) :=
  appendPath h i a j (reversePath h a i l) (appendPath h a b j s r)

theorem cancelLeft : Expected.cancelLeft := by
  intro Γ A x y z p q l h a i j k m n o e
  have H := same a
  have X := same i
  have Yy := same j
  have Z := same k
  have P := same m
  have I := invRel H X Yy P
  have C := catRel H Yy X I Yy P
  have S := idT H Yy Z
  have strip {t} (Tt : M Γ t (ident A y z)) :
      Holds Γ (ident (ident A y z) (cat A y x z (inv A x y p) (cat A x y z p t)) t) := by
    have L := catRel H Yy Yy C Z Tt
    have R := catRel H Yy X I Z (catRel H X Yy P Z Tt)
    have U := catRel H Yy Yy (rf H Yy) Z Tt
    exact appendPath S R L Tt
      (reversePath S L R (assoc a j i j k I.1 m Tt.1))
      (appendPath S L U Tt (mapFirst H Yy Yy Z C (rf H Yy) Tt (leftInv a i j m))
        (leftUnit a j k Tt.1))
  have Q := catRel H X Yy P Z (same n)
  have Vv := catRel H X Yy P Z (same o)
  exact sandwich S (same n) (same o) (catRel H Yy X I Z Q) (catRel H Yy X I Z Vv)
    (strip (same n)) (strip (same o)) (mapSecond H Yy X Z I Q Vv ⟨h,e⟩)

theorem cancelRight : Expected.cancelRight := by
  intro Γ A x y z p q v h a i j k m n o e
  have H := same a
  have X := same i
  have Yy := same j
  have Z := same k
  have Q := same n
  have I := invRel H Yy Z Q
  have C := catRel H Yy Z Q Yy I
  have S := idT H X Yy
  have strip {t} (Tt : M Γ t (ident A x y)) :
      Holds Γ (ident (ident A x y) (cat A x z y (cat A x y z t q) (inv A y z q)) t) := by
    have L := catRel H X Z (catRel H X Yy Tt Z Q) Yy I
    have R := catRel H X Yy Tt Yy C
    exact appendPath S L R Tt (assoc a i j k j Tt.1 n I.1)
      (via S R (symM (catBeta H X Yy Tt))
        (mapSecond H X Yy Yy Tt C (rf H Yy) (rightInv a j k n)))
  have P := catRel H X Yy (same m) Z Q
  have Vv := catRel H X Yy (same o) Z Q
  exact sandwich S (same m) (same o) (catRel H X Z P Yy I) (catRel H X Z Vv Yy I)
    (strip (same m)) (strip (same o)) (mapFirst H X Z Yy P Vv I ⟨h,e⟩)

end PC2D1.FND04.TheoryT.PathOps
