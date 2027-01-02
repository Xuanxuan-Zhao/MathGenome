import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.LiftT
namespace PC2D1.FND04.TheoryT.LiftT
open Judgment Expr Syntax

theorem rr (ρ τ : Nat → Nat) (e : Expr) :
    rename τ (rename ρ e) = rename (fun i => τ (ρ i)) e := by
  induction e generalizing ρ τ with
  | scope e ih =>
    simp only [rename, ih]
    congr 2
    funext i
    cases i <;> rfl
  | _ => simp_all [rename]

theorem sr (σ : Nat → Expr) (ρ : Nat → Nat) (e : Expr) :
    subst σ (rename ρ e) = subst (fun i => σ (ρ i)) e := by
  induction e generalizing ρ σ with
  | scope e ih =>
    simp only [rename, subst, ih]
    congr 2
    funext i
    cases i <;> rfl
  | _ => simp_all [rename, subst]

theorem rs (ρ : Nat → Nat) (σ : Nat → Expr) (e : Expr) :
    rename ρ (subst σ e) = subst (fun i => rename ρ (σ i)) e := by
  induction e generalizing ρ σ with
  | scope e ih =>
    simp only [rename, subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSub, up, rr]; rfl
  | _ => simp_all [rename, subst]

theorem shift (σ : Nat → Expr) (e : Expr) :
    subst (liftSub σ) (up 1 e) = up 1 (subst σ e) := by
  unfold up
  rw [sr, rs]
  rfl

theorem ss (τ σ : Nat → Expr) (e : Expr) :
    subst τ (subst σ e) = subst (fun i => subst τ (σ i)) e := by
  induction e generalizing τ σ with
  | scope e ih =>
    simp only [subst, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [liftSub, shift]
  | _ => simp_all [subst]

theorem varSub (e : Expr) : subst var e = e := by
  have h : liftSub var = var := by funext i; cases i <;> rfl
  induction e <;> simp_all [subst]

theorem shiftVar (e : Expr) : subst (fun i => var (i+1)) e = up 1 e := by
  have h := rs (fun i => i+1) var e
  rw [varSub] at h
  exact h.symm

theorem more (n : Nat) (σ : Nat → Expr) : lifts (n+1) σ = liftSub (lifts n σ) := by
  simp [lifts, Nat.repeat]

theorem upMore (n : Nat) (e : Expr) : up (n+1) e = up 1 (up n e) := by
  unfold up
  rw [rr]
  rfl

theorem upZero (e : Expr) : up 0 e = e := by
  have h := rs (fun i => i+0) var e
  rw [varSub] at h
  exact h.trans (varSub e)

theorem upComm (n : Nat) (σ : Nat → Expr) (e : Expr) :
    subst (lifts n σ) (up n e) = up n (subst σ e) := by
  induction n with
  | zero => rw [upZero, upZero]; rfl
  | succ n ih => rw [more, upMore, shift, ih, ← upMore]

theorem envUp (k : Nat) (a : Expr) (as : List Expr) (e : Expr) :
    subst (env k (a :: as)) (up 1 e) = subst (env k as) e := by
  unfold up
  rw [sr]
  rfl

theorem envNil (k : Nat) (e : Expr) : subst (env k []) e = up k e := by
  have h := rs (fun i => i+k) var e
  rw [varSub] at h
  exact h.symm

theorem exchangeEnv (k : Nat) (σ : Nat → Expr) (B : Expr) (as : List Expr) :
    subst (lifts k σ) (subst (env k as) B) =
    subst (env k (as.map (subst (lifts k σ)))) (subst (lifts as.length σ) B) := by
  rw [ss, ss]
  apply congrArg (fun f => subst f B)
  funext i
  induction as generalizing i with
  | nil =>
    change lifts k σ (i+k) = subst (env k []) (σ i)
    rw [envNil]
    exact upComm k σ (var i)
  | cons a as ih =>
    simp only [List.map_cons, List.length_cons, more]
    cases i with
    | zero => rfl
    | succ i => simp only [liftSub, envUp]; exact ih i

theorem exchange : Expected.exchange := by
  intro σ B args
  exact exchangeEnv 0 σ B args


theorem underComm (k n : Nat) (σ : Nat → Expr) (e : Expr) :
    subst (lifts k (lifts n σ)) (under k n e) = under k n (subst (lifts k σ) e) := by
  unfold under
  rw [sr, rs]
  apply congrArg (fun f => subst f e)
  funext i
  induction k generalizing i with
  | zero => exact upComm n σ (var i)
  | succ k ih =>
    rw [more, more, Nat.repeat]
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftRen, liftSub, ih, up, rr]

theorem atComm (k : Nat) (σ : Nat → Expr) (D a : Expr) :
    subst (lifts k σ) (atNew k D a) =
      atNew k (subst (liftSub σ) D) (subst (lifts k σ) a) :=
  exchangeEnv k σ D [a]

def argSub (σ : Nat → Expr) (a : Arg) : Arg :=
  let τ := lifts a.localCtx.length σ
  ⟨telescope σ a.localCtx, subst τ a.expr, a.classifier.map (subst τ)⟩

theorem lifts0 (σ : Nat → Expr) : lifts 0 σ = σ := rfl
theorem liftZero (σ : Nat → Expr) : liftSub σ 0 = var 0 := rfl
theorem liftSucc (σ : Nat → Expr) (i : Nat) : liftSub σ (i+1) = up 1 (σ i) := rfl

theorem comm01 (σ : Nat → Expr) (e : Expr) : subst (liftSub (σ)) (up 1 e) = up 1 (subst (σ) e) := upComm 1 σ e
theorem comm11 (σ : Nat → Expr) (e : Expr) : subst (liftSub (liftSub (σ))) (under 1 1 e) = under 1 1 (subst (liftSub (σ)) e) := underComm 1 1 σ e
theorem comm21 (σ : Nat → Expr) (e : Expr) : subst (liftSub (liftSub (liftSub (σ)))) (under 2 1 e) = under 2 1 (subst (liftSub (liftSub (σ))) e) := underComm 2 1 σ e
theorem comm31 (σ : Nat → Expr) (e : Expr) : subst (liftSub (liftSub (liftSub (liftSub (σ))))) (under 3 1 e) = under 3 1 (subst (liftSub (liftSub (liftSub (σ)))) e) := underComm 3 1 σ e
theorem at1 (σ : Nat → Expr) (D a : Expr) : subst (liftSub (σ)) (atNew 1 D a) = atNew 1 (subst (liftSub σ) D) (subst (liftSub (σ)) a) := atComm 1 σ D a
theorem comm02 (σ : Nat → Expr) (e : Expr) : subst (liftSub (liftSub (σ))) (up 2 e) = up 2 (subst (σ) e) := upComm 2 σ e
theorem at2 (σ : Nat → Expr) (D a : Expr) : subst (liftSub (liftSub (σ))) (atNew 2 D a) = atNew 2 (subst (liftSub σ) D) (subst (liftSub (liftSub (σ))) a) := atComm 2 σ D a
theorem comm03 (σ : Nat → Expr) (e : Expr) : subst (liftSub (liftSub (liftSub (σ)))) (up 3 e) = up 3 (subst (σ) e) := upComm 3 σ e
theorem comm13 (σ : Nat → Expr) (e : Expr) : subst (liftSub (liftSub (liftSub (liftSub (σ))))) (under 1 3 e) = under 1 3 (subst (liftSub (σ)) e) := underComm 1 3 σ e
theorem at3 (σ : Nat → Expr) (D a : Expr) : subst (liftSub (liftSub (liftSub (σ)))) (atNew 3 D a) = atNew 3 (subst (liftSub σ) D) (subst (liftSub (liftSub (liftSub (σ)))) a) := atComm 3 σ D a
theorem comm04 (σ : Nat → Expr) (e : Expr) : subst (liftSub (liftSub (liftSub (liftSub (σ))))) (up 4 e) = up 4 (subst (σ) e) := upComm 4 σ e
theorem exchangeAux (σ : Nat → Expr) (B : Expr) (as : List Expr) :
    subst σ (inst B as) = inst (subst (lifts as.length σ) B) (as.map (subst σ)) :=
  exchange σ B as
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
theorem treeSectionAux (σ : Nat → Expr) (A B D d a f : Expr) :
  subst σ (recursiveSection A B D d a f) =
    recursiveSection (subst σ A) (subst (liftSub σ) B) (subst (liftSub σ) D)
      (subst (lifts 3 σ) d) (subst σ a) (subst σ f) := by
  simp only [recursiveSection, argSub, telescope, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil, Option.map, more, lifts0, subst, liftZero, liftSucc, Nat.reduceAdd, comm01,
      comm11, comm21, comm31, at1, comm02, at2, comm03, comm13, at3, comm04, exchangeAux,
      Syntax.pi, Syntax.sigma, Syntax.tree, Syntax.lam, Syntax.app, Syntax.pair, Syntax.fst,
      Syntax.snd, Syntax.ident, Syntax.refl, Syntax.based, Syntax.void, Syntax.unit, Syntax.nat,
      Syntax.univ, Syntax.star, Syntax.plus, Syntax.left, Syntax.right, Syntax.zero, Syntax.succ,
      Syntax.abort, Syntax.unitRec, Syntax.cases, Syntax.natRec, Syntax.el, Syntax.cVoid,
      Syntax.cUnit, Syntax.cNat, Syntax.cPlus, Syntax.cPi, Syntax.cSigma, Syntax.cTree,
      Syntax.cId, Syntax.sup, Syntax.treeRec, Syntax.arr, Syntax.ihType, Syntax.stepResult]
  <;> rfl
theorem treeSection : Expected.treeSection := treeSectionAux

theorem mapForm {h xs e C} (σ : Nat → Expr) (d : Form h xs e C) :
    Form h (xs.map (argSub σ)) (subst σ e) (C.map (subst σ)) := by
  cases d
  all_goals simp only [treeSectionAux, argSub, telescope, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, Option.map, more, lifts0, subst, liftZero, liftSucc,
      Nat.reduceAdd, comm01, comm11, comm21, comm31, at1, comm02, at2, comm03, comm13, at3,
      comm04, exchangeAux, Syntax.pi, Syntax.sigma, Syntax.tree, Syntax.lam, Syntax.app,
      Syntax.pair, Syntax.fst, Syntax.snd, Syntax.ident, Syntax.refl, Syntax.based, Syntax.void,
      Syntax.unit, Syntax.nat, Syntax.univ, Syntax.star, Syntax.plus, Syntax.left, Syntax.right,
      Syntax.zero, Syntax.succ, Syntax.abort, Syntax.unitRec, Syntax.cases, Syntax.natRec,
      Syntax.el, Syntax.cVoid, Syntax.cUnit, Syntax.cNat, Syntax.cPlus, Syntax.cPi, Syntax.cSigma,
      Syntax.cTree, Syntax.cId, Syntax.sup, Syntax.treeRec, Syntax.arr, Syntax.ihType,
      Syntax.stepResult]
  case pi => apply Form.pi
  case sigma => apply Form.sigma
  case tree => apply Form.tree
  case lam => apply Form.lam
  case app => apply Form.app
  case pair => apply Form.pair
  case fst => apply Form.fst
  case snd => apply Form.snd
  case ident => apply Form.ident
  case refl => apply Form.refl
  case based => apply Form.based
  case void => apply Form.void
  case unit => apply Form.unit
  case nat => apply Form.nat
  case univ => apply Form.univ
  case star => apply Form.star
  case plus => apply Form.plus
  case left => apply Form.left
  case right => apply Form.right
  case zero => apply Form.zero
  case succ => apply Form.succ
  case abort => apply Form.abort
  case unitRec => apply Form.unitRec
  case cases => apply Form.cases
  case natRec => apply Form.natRec
  case el => apply Form.el
  case cVoid => apply Form.cVoid
  case cUnit => apply Form.cUnit
  case cNat => apply Form.cNat
  case cPlus => apply Form.cPlus
  case cPi => apply Form.cPi
  case cSigma => apply Form.cSigma
  case cTree => apply Form.cTree
  case cId => apply Form.cId
  case sup => apply Form.sup
  case treeRec => apply Form.treeRec
theorem mapCompute {h xs e u C} (σ : Nat → Expr) (d : Compute h xs e u C) :
    Compute h (xs.map (argSub σ)) (subst σ e) (subst σ u) (C.map (subst σ)) := by
  cases d
  all_goals simp only [treeSectionAux, argSub, telescope, List.map_cons, List.map_nil,
      List.length_cons, List.length_nil, Option.map, more, lifts0, subst, liftZero, liftSucc,
      Nat.reduceAdd, comm01, comm11, comm21, comm31, at1, comm02, at2, comm03, comm13, at3,
      comm04, exchangeAux, Syntax.pi, Syntax.sigma, Syntax.tree, Syntax.lam, Syntax.app,
      Syntax.pair, Syntax.fst, Syntax.snd, Syntax.ident, Syntax.refl, Syntax.based, Syntax.void,
      Syntax.unit, Syntax.nat, Syntax.univ, Syntax.star, Syntax.plus, Syntax.left, Syntax.right,
      Syntax.zero, Syntax.succ, Syntax.abort, Syntax.unitRec, Syntax.cases, Syntax.natRec,
      Syntax.el, Syntax.cVoid, Syntax.cUnit, Syntax.cNat, Syntax.cPlus, Syntax.cPi, Syntax.cSigma,
      Syntax.cTree, Syntax.cId, Syntax.sup, Syntax.treeRec, Syntax.arr, Syntax.ihType,
      Syntax.stepResult]
  case beta => apply Compute.beta
  case eta => apply Compute.eta
  case first => apply Compute.first
  case second => apply Compute.second
  case pairEta => apply Compute.pairEta
  case basedRefl => apply Compute.basedRefl
  case atStar => apply Compute.atStar
  case left => apply Compute.left
  case right => apply Compute.right
  case atZero => apply Compute.atZero
  case atSucc => apply Compute.atSucc
  case atSup => apply Compute.atSup
  case cVoid => apply Compute.cVoid
  case cUnit => apply Compute.cUnit
  case cNat => apply Compute.cNat
  case cPlus => apply Compute.cPlus
  case cPi => apply Compute.cPi
  case cSigma => apply Compute.cSigma
  case cTree => apply Compute.cTree
  case cId => apply Compute.cId

/- A route starts with a context map and records the binders crossed
in a premise. Its steps do not assume formation of the new types.
The validity case of transform proves those types well formed and
recovers a genuine map at the end of the route. -/
abbrev Rel := Ctx → Ctx → (Nat → Expr) → Prop
structure Closed (M : Rel) : Prop where
  target : ∀ {Γ Δ σ}, M Γ Δ σ → T (valid Δ)
  lookup : ∀ {Γ Δ σ i A}, M Γ Δ σ → Γ[i]? = some A →
    T (tm Δ (σ i) (subst σ (up (i+1) A)))
  extend : ∀ {Γ Δ σ A}, M Γ Δ σ → T (ty Δ (subst σ A)) →
    M (A :: Γ) (subst σ A :: Δ) (liftSub σ)

inductive Route (M : Rel) : Rel where
  | root {Γ Δ σ} : M Γ Δ σ → Route M Γ Δ σ
  | step {Γ Δ σ A} : Route M Γ Δ σ →
      Route M (A :: Γ) (subst σ A :: Δ) (liftSub σ)

variable {M : Rel} {Γ Δ : Ctx} {σ : Nat → Expr}

theorem Route.tel (r : Route M Γ Δ σ) (Ξ : Ctx) :
    Route M (Ξ ++ Γ) (telescope σ Ξ ++ Δ) (lifts Ξ.length σ) := by
  induction Ξ with
  | nil => exact r
  | cons A Ξ ih =>
    simp only [List.cons_append, telescope, List.length_cons, more]
    exact .step ih

def Result (M : Rel) : Judgment → Prop
  | valid Γ => ∀ {Δ σ}, Route M Γ Δ σ → M Γ Δ σ
  | has Γ e C => ∀ {Δ σ}, Route M Γ Δ σ → T (has Δ (subst σ e) (C.map (subst σ)))
  | equal Γ e f C => ∀ {Δ σ}, Route M Γ Δ σ →
      T (equal Δ (subst σ e) (subst σ f) (C.map (subst σ)))

theorem getElem_fin {α : Type} (l : List α) (i : Fin l.length) : l[i] = l[i.val] := rfl
noncomputable def checks {xs : List Arg} (r : Route M Γ Δ σ)
    (ih : ∀ i : Fin xs.length, Result M (Arg.check Γ xs[i])) :
    ∀ i : Fin (xs.map (argSub σ)).length, Deriv base (Arg.check Δ (xs.map (argSub σ))[i]) := by
  intro i
  let j : Fin xs.length := ⟨i.val, by simpa using i.isLt⟩
  simp only [getElem_fin, List.getElem_map]
  exact Classical.choice (ih j (r.tel xs[j].localCtx))

theorem depths {h xs ys t u C E} (a : Form h xs t C) (b : Form h ys u E) :
    xs.map (fun x => x.localCtx.length) = ys.map (fun x => x.localCtx.length) := by
  cases a <;> cases b <;> rfl



noncomputable def compares {xs ys : List Arg} (r : Route M Γ Δ σ)
    (dep : xs.map (fun x => x.localCtx.length) = ys.map (fun x => x.localCtx.length))
    (ih : ∀ i : Fin (List.zipWith (Arg.compare Γ) xs ys).length,
      Result M (List.zipWith (Arg.compare Γ) xs ys)[i]) :
    let zs := List.zipWith (Arg.compare Δ) (xs.map (argSub σ)) (ys.map (argSub σ))
    ∀ i : Fin zs.length, Deriv base zs[i] := by
  dsimp only
  intro i
  let j : Fin (List.zipWith (Arg.compare Γ) xs ys).length := ⟨i.val, by simpa using i.isLt⟩
  have h := ih j
  simp only [getElem_fin, List.getElem_zipWith, List.getElem_map] at h ⊢
  have hi := i.isLt
  simp only [List.length_zipWith, List.length_map] at hi
  have eq := congrArg (fun l : List Nat => l[i.val]?) dep
  simp only [List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_min.mp hi).1,
    List.getElem?_eq_getElem (Nat.lt_min.mp hi).2, Option.map, Option.some.injEq] at eq
  unfold Arg.compare argSub
  dsimp only
  rw [← eq]
  exact Classical.choice (h (r.tel _))

theorem transform (c : Closed M) {j} (d : Deriv base j) : Result M j := by
  induction d with
  | empty =>
    intro Δ σ r
    cases r with | root m => exact m
  | extend _ _ iv it =>
    intro Δ σ r
    cases r with
    | root m => exact m
    | step r => exact c.extend (iv r) (it r)
  | lookup _ h iv =>
    intro Δ σ r
    exact c.lookup (iv r) h
  | form ok f _ _ iv ih =>
    intro Δ σ r
    exact ⟨.form ok (mapForm σ f) (Classical.choice (c.target (iv r))) (checks r ih)⟩
  | compute ok f _ _ iv ih =>
    intro Δ σ r
    exact ⟨.compute ok (mapCompute σ f) (Classical.choice (c.target (iv r))) (checks r ih)⟩
  | congr ok f g len _ _ _ _ iv ix iy iz =>
    intro Δ σ r
    exact ⟨.congr ok (mapForm σ f) (mapForm σ g) (by simpa using len)
      (Classical.choice (c.target (iv r))) (checks r ix) (checks r iy)
      (compares r (depths f g) iz)⟩
  | reflexive _ ih =>
    intro Δ σ r
    exact ⟨.reflexive (Classical.choice (ih r))⟩
  | symmetric _ ih =>
    intro Δ σ r
    exact ⟨.symmetric (Classical.choice (ih r))⟩
  | transitive _ _ ih ig =>
    intro Δ σ r
    exact ⟨.transitive (Classical.choice (ih r)) (Classical.choice (ig r))⟩
  | convert _ _ ih ig =>
    intro Δ σ r
    exact ⟨.convert (Classical.choice (ih r)) (Classical.choice (ig r))⟩
  | convertEq _ _ ih ig =>
    intro Δ σ r
    exact ⟨.convertEq (Classical.choice (ih r)) (Classical.choice (ig r))⟩
  | additional h => exact False.elim h


theorem transport (c : Closed M) (r : Route M Γ Δ σ) : Transport Γ Δ σ where
  valid d := c.target (transform c (Classical.choice d) r)
  has d := transform c (Classical.choice d) r
  equal d := transform c (Classical.choice d) r

theorem extendValid {A} (v : T (valid Γ)) (a : T (ty Γ A)) : T (valid (A :: Γ)) :=
  ⟨.extend (Classical.choice v) (Classical.choice a)⟩

/-- Variable maps prove weakening without using substitution of terms. -/
def Ren : Rel := fun Γ Δ σ => T (valid Δ) ∧
  ∀ {i A}, Γ[i]? = some A → ∃ j B, Δ[j]? = some B ∧ σ i = var j ∧
    subst σ (up (i+1) A) = up (j+1) B

theorem renClosed : Closed Ren where
  target m := m.1
  lookup := by
    intro Γ Δ σ i A m h
    obtain ⟨j,B,hj,e,f⟩ := m.2 h
    rw [e,f]
    exact ⟨.lookup (Classical.choice m.1) hj⟩
  extend := by
    intro Γ Δ σ A m a
    refine ⟨extendValid m.1 a, ?_⟩
    intro i B h
    cases i with
    | zero =>
      simp at h
      subst B
      exact ⟨0,_,rfl,rfl,shift σ A⟩
    | succ i =>
      obtain ⟨j,C,hj,e,f⟩ := m.2 (i := i) (A := B) h
      refine ⟨j+1,C,hj,by rw [liftSucc,e]; rfl,?_⟩
      rw [upMore (i+1), shift, f, ← upMore]

theorem weaken : Expected.weaken := by
  intro Γ A v a Ξ
  have m : Ren Γ (A :: Γ) (fun i => var (i+1)) := by
    refine ⟨extendValid v a, ?_⟩
    intro i B h
    exact ⟨i+1,B,h,rfl,by rw [shiftVar, ← upMore]⟩
  exact transport renClosed ((Route.root m).tel Ξ)

theorem wkTerm {A t B} (v : T (valid Γ)) (a : T (ty Γ A)) (tB : T (tm Γ t B)) :
    T (tm (A :: Γ) (up 1 t) (up 1 B)) := by
  have h := (weaken v a []).has tB
  change T (tm (A :: Γ) (subst (fun i => var (i+1)) t) (subst (fun i => var (i+1)) B)) at h
  rwa [shiftVar, shiftVar] at h

/-- General maps can now use weakening on the older components. -/
def Mor : Rel := fun Γ Δ σ => T (valid Δ) ∧
  ∀ {i A}, Γ[i]? = some A → T (tm Δ (σ i) (subst σ (up (i+1) A)))

theorem morClosed : Closed Mor where
  target m := m.1
  lookup m h := m.2 h
  extend := by
    intro Γ Δ σ A m a
    have v := extendValid m.1 a
    refine ⟨v, ?_⟩
    intro i B h
    cases i with
    | zero =>
      simp at h
      subst B
      rw [show 0+1 = 1 from rfl, shift]
      exact ⟨.lookup (Classical.choice v) (i := 0) rfl⟩
    | succ i =>
      rw [upMore (i+1), shift]
      exact wkTerm m.1 a (m.2 (i := i) (A := B) h)

theorem toMor {s} (d : TypedSub base Δ Γ s) : Mor Γ Δ (env 0 s) := by
  induction d with
  | nil v => exact ⟨v,by simp⟩
  | @cons Γ s A a _ _ ha ih =>
    refine ⟨ih.1, ?_⟩
    intro i B h
    cases i with
    | zero =>
      simp at h
      subst B
      rw [show 0+1 = 1 from rfl, envUp]
      exact ha
    | succ i =>
      rw [upMore (i+1), envUp]
      exact ih.2 (i := i) (A := B) h

theorem reindex : Expected.reindex := by
  intro Γ Δ s h Ξ
  exact transport morClosed ((Route.root (toMor h)).tel Ξ)


/- Extending a finite list and lifting its total environment need
only coincide within the source context. Establish this restriction
for every formed expression before weakening a typed list. -/
def Agree (n : Nat) (σ τ : Nat → Expr) : Prop := ∀ i, i < n → σ i = τ i

theorem agreeLift {n τ} (h : Agree n σ τ) (k : Nat) :
    Agree (k+n) (lifts k σ) (lifts k τ) := by
  induction k with
  | zero => rw [Nat.zero_add]; exact h
  | succ k ih =>
    rw [Nat.succ_add, more, more]
    intro i hi
    cases i with
    | zero => rfl
    | succ i => rw [liftSucc, liftSucc, ih i (Nat.lt_of_succ_lt_succ hi)]

theorem formDetermined {h xs ys t u C E} (a : Form h xs t C) (b : Form h ys u E)
    (e : xs.map Arg.expr = ys.map Arg.expr) : t = u := by
  cases a <;> cases b <;> simp at e <;> first | rfl | solve | subst_vars; rfl | obtain ⟨_,_⟩ := e; simp_all

def Scoped : Judgment → Prop
  | has Γ t _ => ∀ σ τ, Agree Γ.length σ τ → subst σ t = subst τ t
  | _ => True

theorem scopedDeriv {j} (d : Deriv base j) : Scoped j := by
  induction d with
  | lookup _ h _ =>
    intro σ τ a
    exact a _ (List.getElem?_eq_some_iff.mp h).choose
  | form _ f _ _ _ ih =>
    intro σ τ a
    apply formDetermined (mapForm σ f) (mapForm τ f)
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    apply ih ⟨i,hi⟩
    rw [List.length_append]
    exact agreeLift a _
  | convert _ _ ih _ => exact ih
  | additional h => exact False.elim h
  | _ => trivial


theorem substAgree {t C τ} (d : T (has Γ t C)) (a : Agree Γ.length σ τ) :
    subst σ t = subst τ t := scopedDeriv (Classical.choice d) σ τ a

theorem sizeSub {s} (d : TypedSub base Δ Γ s) : Γ.length = s.length := by
  induction d <;> simp_all

theorem envMap (s : List Expr) :
    Agree s.length (env 0 (s.map (up 1))) (fun i => up 1 (env 0 s i)) := by
  induction s with
  | nil => simp [Agree]
  | cons x s ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem wkSub {s B} (d : TypedSub base Δ Γ s) (b : T (ty Δ B)) :
    TypedSub base (B :: Δ) Γ (s.map (up 1)) := by
  induction d with
  | nil v => exact .nil (extendValid v b)
  | @cons Γ s A a d h t ih =>
    have eq : inst A (s.map (up 1)) = up 1 (inst A s) := by
      unfold inst up
      rw [rs]
      apply substAgree h
      rw [sizeSub d]
      exact envMap s
    apply TypedSub.cons ih h
    rw [eq]
    exact wkTerm (toMor d).1 b t

theorem invertValid {A} (v : T (valid (A :: Γ))) : T (valid Γ) ∧ T (ty Γ A) := by
  obtain ⟨d⟩ := v
  cases d with
  | extend g a => exact ⟨⟨g⟩,⟨a⟩⟩
  | additional h => exact False.elim h

theorem liftOne {s A} (d : TypedSub base Δ Γ s) (a : T (ty Γ A))
    (eq : Agree Γ.length (env 0 s) σ) :
    TypedSub base (subst σ A :: Δ) (A :: Γ) (extendSub s) ∧
    Agree (A :: Γ).length (env 0 (extendSub s)) (liftSub σ) := by
  have b : T (ty Δ (subst σ A)) := by
    rw [← substAgree a eq]
    exact (reindex d []).has a
  have m : Agree Γ.length (env 0 (s.map (up 1))) (fun i => up 1 (σ i)) := by
    intro i hi
    exact (envMap s i (sizeSub d ▸ hi)).trans (congrArg (up 1) (eq i hi))
  constructor
  · apply TypedSub.cons (wkSub d b) a
    have e : inst A (s.map (up 1)) = up 1 (subst σ A) := by
      unfold inst up
      rw [rs]
      exact substAgree a m
    rw [e]
    exact ⟨.lookup (Classical.choice (extendValid (toMor d).1 b)) (i := 0) rfl⟩
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => exact m i (Nat.lt_of_succ_lt_succ hi)

theorem liftAgree {s} (d : TypedSub base Δ Γ s) (Ξ : Ctx) (v : T (valid (Ξ ++ Γ))) :
    TypedSub base (telescope (env 0 s) Ξ ++ Δ) (Ξ ++ Γ) (Nat.repeat extendSub Ξ.length s) ∧
    Agree (Ξ ++ Γ).length (env 0 (Nat.repeat extendSub Ξ.length s)) (lifts Ξ.length (env 0 s)) := by
  induction Ξ with
  | nil => exact ⟨d, fun _ _ => rfl⟩
  | cons A Ξ ih =>
    obtain ⟨g,a⟩ := invertValid v
    obtain ⟨p,q⟩ := ih g
    simp only [List.cons_append, telescope, List.length_cons, Nat.repeat, more]
    exact liftOne p a q

theorem liftTyped : Expected.liftTyped := by
  intro Γ Δ s d Ξ v
  exact (liftAgree d Ξ v).1

end PC2D1.FND04.TheoryT.LiftT

