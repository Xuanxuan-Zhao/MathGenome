import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PathOps

namespace PC2D1.FND04.TheoryT.D03_01
open Expr Syntax Judgment PathOps LiftT C04_01 C04_02
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem lawsThm : laws :=
  ⟨leftUnit, rightUnit, leftInv, rightInv, assoc, trCat, trInv, invTr,
   apCat, apInv, apComp, dependent, natural, fiberTransport, cancelLeft, cancelRight⟩

theorem comm12 (σ : Nat → Expr) (B : Expr) :
    subst (liftSub (liftSub (liftSub σ))) (under 1 2 B) =
      under 1 2 (subst (liftSub σ) B) := underComm 1 2 σ B

theorem dropB (p B : Expr) : subst (liftSub (env 0 [p])) (under 1 1 B) = B := by
  unfold under
  rw [sr]
  have e : (fun i => liftSub (env 0 [p]) (Nat.repeat liftRen 1 (· + 1) i)) = var := by
    funext i; cases i <;> rfl
  rw [e,varSub]

theorem dropOne (p B : Expr) : subst (env 0 [p]) (up 1 B) = B := dropUp p B

theorem shiftB (B : Expr) : subst (liftSub (fun i => var (i+1))) B = under 1 1 B := by
  have e : liftSub (fun i => var (i+1)) = fun i => var (liftRen (· + 1) i) := by
    funext i; cases i <;> rfl
  rw [e]
  exact (sr var (liftRen (· + 1)) B).symm.trans (varSub _)

theorem s_sigma (σ : Nat → Expr) (A B : Expr) :
    subst σ (sigma A B) =
      sigma (subst σ A) (subst (liftSub σ) B) := by
  rfl

theorem w_sigma (A B : Expr) :
    up 1 (sigma A B) = sigma (up 1 A) (under 1 1 B) := by
  simpa only [shiftB, shiftVar] using s_sigma (fun i => var (i+1)) A B

theorem s_pair (σ : Nat → Expr) (A B x t : Expr) :
    subst σ (pair A B x t) =
      pair (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ t) := by
  rfl

theorem w_pair (A B x t : Expr) :
    up 1 (pair A B x t) = pair (up 1 A) (under 1 1 B) (up 1 x) (up 1 t) := by
  simpa only [shiftB, shiftVar] using s_pair (fun i => var (i+1)) A B x t

theorem s_fst (σ : Nat → Expr) (A B w : Expr) :
    subst σ (fst A B w) =
      fst (subst σ A) (subst (liftSub σ) B) (subst σ w) := by
  rfl

theorem s_snd (σ : Nat → Expr) (A B w : Expr) :
    subst σ (snd A B w) =
      snd (subst σ A) (subst (liftSub σ) B) (subst σ w) := by
  rfl

theorem s_based (σ : Nat → Expr) (A x D d y p : Expr) : subst σ (based A x D d y p) = based (subst σ A) (subst σ x) (subst (liftSub (liftSub σ)) D) (subst σ d) (subst σ y) (subst σ p) := rfl

theorem s_lam (σ : Nat → Expr) (A B b : Expr) :
    subst σ (lam A B b) =
      lam (subst σ A) (subst (liftSub σ) B) (subst (liftSub σ) b) := by
  rfl

theorem s_fiber (σ : Nat → Expr) (A B x u y t : Expr) :
    subst (liftSub σ) (fiber A B x u y t) =
      fiber (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ t) := by
  simp only [fiber, subId, subtr, subInst, comm01, comm11, subVar, liftZero]
  <;> rfl

theorem w_fiber (A B x u y t : Expr) :
    under 1 1 (fiber A B x u y t) = fiber (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) := by
  simpa only [shiftB, shiftVar] using s_fiber (fun i => var (i+1)) A B x u y t

theorem s_code (σ : Nat → Expr) (A B x u y t : Expr) :
    subst σ (code A B x u y t) =
      code (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ t) := by
  simp only [code, s_sigma, subId, s_fiber]
  <;> rfl

theorem w_code (A B x u y t : Expr) :
    up 1 (code A B x u y t) = code (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) := by
  simpa only [shiftB, shiftVar] using s_code (fun i => var (i+1)) A B x u y t

theorem s_proj (σ : Nat → Expr) (A B : Expr) :
    subst σ (proj A B) =
      proj (subst σ A) (subst (liftSub σ) B) := by
  simp only [proj, s_lam, s_sigma, s_fst, comm01, comm11, subVar, liftZero]
  <;> rfl

theorem w_proj (A B : Expr) :
    up 1 (proj A B) = proj (up 1 A) (under 1 1 B) := by
  simpa only [shiftB, shiftVar] using s_proj (fun i => var (i+1)) A B

def pack (A B x u y p t q : Expr) :=
  pair (ident A x y) (fiber A B x u y t) p q

theorem s_pack (σ : Nat → Expr) (A B x u y p t q : Expr) :
    subst σ (pack A B x u y p t q) =
      pack (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ p) (subst σ t) (subst σ q) := by
  simp only [pack, s_pair, subId, s_fiber]
  <;> rfl

def origin (A B x u : Expr) :=
  pack A B x u x (refl A x) u (refl (inst B [x]) u)

theorem s_origin (σ : Nat → Expr) (A B x u : Expr) :
    subst σ (origin A B x u) =
      origin (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) := by
  simp only [origin, s_pack, subrefl, subInst]
  <;> rfl

def out (A B x u w : Expr) :=
  code A B x u (fst A B w) (snd A B w)

theorem s_out (σ : Nat → Expr) (A B x u w : Expr) :
    subst σ (out A B x u w) =
      out (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ w) := by
  simp only [out, s_code, s_fst, s_snd]
  <;> rfl

def encode (A B x u w r : Expr) :=
  based (sigma A B) (pair A B x u)
    (out (up 2 A) (under 1 2 B) (up 2 x) (up 2 u) (var 1))
    (origin A B x u) w r

theorem s_encode (σ : Nat → Expr) (A B x u w r : Expr) :
    subst σ (encode A B x u w r) =
      encode (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ w) (subst σ r) := by
  simp only [encode, s_based, s_sigma, s_pair, s_out, comm02, comm12, subVar, liftSucc, liftZero, s_origin]
  <;> rfl

theorem w_encode (A B x u w r : Expr) :
    up 1 (encode A B x u w r) = encode (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 w) (up 1 r) := by
  simpa only [shiftB, shiftVar] using s_encode (fun i => var (i+1)) A B x u w r

def line (A B x u w : Expr) :=
  ident (sigma A B) (pair A B x u) w

theorem s_line (σ : Nat → Expr) (A B x u w : Expr) :
    subst σ (line A B x u w) =
      line (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ w) := by
  simp only [line, subId, s_sigma, s_pair]
  <;> rfl

def target (A B x u y t : Expr) :=
  line A B x u (pair A B y t)

theorem s_target (σ : Nat → Expr) (A B x u y t : Expr) :
    subst σ (target A B x u y t) =
      target (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ t) := by
  simp only [target, s_line, s_pair]
  <;> rfl

/-- Lift the base path to a pair path ending at the transported element. -/

def along (A B x u y p : Expr) :=
  based A x
    (target (up 2 A) (under 1 2 B) (up 2 x) (up 2 u) (var 1)
      (tr (up 2 A) (under 1 2 B) (up 2 x) (var 1) (var 0) (up 2 u)))
    (refl (sigma A B) (pair A B x u)) y p

theorem s_along (σ : Nat → Expr) (A B x u y p : Expr) :
    subst σ (along A B x u y p) =
      along (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ p) := by
  simp only [along, s_based, s_target, comm02, comm12, subVar, liftSucc, liftZero, subtr, subrefl, s_sigma, s_pair]
  <;> rfl

/-- Induct on the fiber path, starting with the lifted base path. -/

def joinPath (A B x u y p t q : Expr) :=
  based (inst B [y]) (tr A B x y p u)
    (target (up 2 A) (under 1 2 B) (up 2 x) (up 2 u) (up 2 y) (var 1))
    (along A B x u y p) t q

theorem s_joinPath (σ : Nat → Expr) (A B x u y p t q : Expr) :
    subst σ (joinPath A B x u y p t q) =
      joinPath (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ p) (subst σ t) (subst σ q) := by
  simp only [joinPath, s_based, subInst, subtr, s_target, comm02, comm12, subVar, liftSucc, liftZero, s_along]
  <;> rfl

def decode (A B x u y t c : Expr) :=
  joinPath A B x u y (fst (ident A x y) (fiber A B x u y t) c) t
    (snd (ident A x y) (fiber A B x u y t) c)

theorem s_decode (σ : Nat → Expr) (A B x u y t c : Expr) :
    subst σ (decode A B x u y t c) =
      decode (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ t) (subst σ c) := by
  simp only [decode, s_joinPath, s_fst, s_snd, subId, s_fiber]
  <;> rfl

theorem w_decode (A B x u y t c : Expr) :
    up 1 (decode A B x u y t c) = decode (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) (up 1 c) := by
  simpa only [shiftB, shiftVar] using s_decode (fun i => var (i+1)) A B x u y t c

def back (A B x u w r : Expr) :=
  ident (line A B x u w) (decode A B x u (fst A B w) (snd A B w) (encode A B x u w r)) r

theorem s_back (σ : Nat → Expr) (A B x u w r : Expr) :
    subst σ (back A B x u w r) =
      back (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ w) (subst σ r) := by
  simp only [back, subId, s_line, s_decode, s_fst, s_snd, s_encode]
  <;> rfl

def forth (A B x u y p t q : Expr) :=
  ident (code A B x u y t)
    (encode A B x u (pair A B y t) (joinPath A B x u y p t q)) (pack A B x u y p t q)

theorem s_forth (σ : Nat → Expr) (A B x u y p t q : Expr) :
    subst σ (forth A B x u y p t q) =
      forth (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ y) (subst σ p) (subst σ t) (subst σ q) := by
  simp only [forth, subId, s_code, s_encode, s_pair, s_joinPath, s_pack]
  <;> rfl

def checkProj (A B x u w r : Expr) :=
  ident (ident A x (fst A B w))
    (fst (ident A x (fst A B w)) (fiber A B x u (fst A B w) (snd A B w)) (encode A B x u w r))
    (ap (sigma A B) A (proj A B) (pair A B x u) w r)

theorem s_checkProj (σ : Nat → Expr) (A B x u w r : Expr) :
    subst σ (checkProj A B x u w r) =
      checkProj (subst σ A) (subst (liftSub σ) B) (subst σ x) (subst σ u) (subst σ w) (subst σ r) := by
  simp only [checkProj, subId, s_fst, s_snd, s_fiber, s_encode, subap, s_sigma, s_proj, s_pair]
  <;> rfl
macro "cleanSub" : tactic => `(tactic| (rw [inst]; simp only [subId, subrefl, subtr, subap, subEv, subInst, s_sigma, s_pair, s_fst, s_snd, s_based, s_lam, s_fiber, s_code, s_proj, s_pack, s_origin, s_out, s_encode, s_line, s_target, s_along, s_joinPath, s_decode, s_back, s_forth, s_checkProj, sub2, subB, dropOne, dropB, subVar, env0, env1]))

variable {Γ : Ctx} {A B x u y t w r p q c z a b d e D P Q f g : Expr}

theorem rev (h : Ty Γ A B) : Ty Γ B A :=
  ⟨h.2.1,h.1,⟨.symmetric (Classical.choice h.2.2)⟩⟩

theorem first (h : Y Γ A) (i : Y (A :: Γ) B) (j : M Γ x A) (k : M Γ u (inst B [x])) :
    Tm Γ (fst A B (pair A B x u)) x A :=
  computation (.first A B x u) (ok h)
    (Fin.cases h.1 (Fin.cases i.1 (Fin.cases j.1 (Fin.cases k.1 (fun i => Fin.elim0 i)))))

theorem second (h : Y Γ A) (i : Y (A :: Γ) B) (j : M Γ x A) (k : M Γ u (inst B [x])) :
    Tm Γ (snd A B (pair A B x u)) u (inst B [x]) :=
  computation (.second A B x u) (ok h)
    (Fin.cases h.1 (Fin.cases i.1 (Fin.cases j.1 (Fin.cases k.1 (fun i => Fin.elim0 i)))))

theorem eta (h : Y Γ A) (i : Y (A :: Γ) B) (j : M Γ w (sigma A B)) :
    Tm Γ (pair A B (fst A B w) (snd A B w)) w (sigma A B) :=
  computation (.pairEta A B w) (ok h)
    (Fin.cases h.1 (Fin.cases i.1 (Fin.cases j.1 (fun i => Fin.elim0 i))))

theorem wInst (B x : Expr) : up 1 (inst B [x]) = inst (under 1 1 B) [up 1 x] := by
  simpa only [shiftB,shiftVar] using subInst (fun i => var (i+1)) B x

theorem ret {s v : Expr} (i : Tm Γ s v A) (j : A = B) : Tm Γ s v B := j ▸ i

structure Base (Γ : Ctx) (A B x u : Expr) : Prop where
  tyA : Y Γ A
  fam : Y (A :: Γ) B
  pt : M Γ x A
  val : M Γ u (inst B [x])

namespace Base
variable (h : Base Γ A B x u)
include h

theorem total : Y Γ (sigma A B) := relsigma (ok h.tyA) h.tyA h.fam

theorem start : M Γ (pair A B x u) (sigma A B) := relpair (ok h.tyA) h.tyA h.fam h.pt h.val

theorem here : Y Γ (inst B [x]) := sub h.fam h.pt

theorem push (i : Y Γ D) : Base (D :: Γ) (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) :=
  ⟨wk i.1 h.tyA,wkB i.1 h.fam,wkM i.1 h.pt,by rw [← wInst]; exact wkM i.1 h.val⟩

theorem raise (i : Y Γ D) (j : M Γ z D) :
    Base (JCtx Γ D z) (up 2 A) (under 1 2 B) (up 2 x) (up 2 u) :=
  ⟨liftY i j h.tyA,liftB i j h.fam,liftM i j h.pt,by rw [← upInst]; exact liftM i j h.val⟩

theorem moveTr (i : Tm Γ y z A) (j : Tm Γ p a (ident A x y)) :
    Tm Γ (tr A B x y p u) (tr A B x z a u) (inst B [y]) := by
  have hd := wk (slot h.tyA h.pt).1 h.fam
  have e := relbased (ok h.tyA) h.tyA h.pt hd (d := u) (d' := u) (by
    simp only [inst,envUp,env,envNil,upZero]; exact h.val) i j
  simp only [inst,envUp,env,envNil,upZero] at e
  exact e

theorem fiberRel (i : Tm Γ y z A) (k : Tm Γ t b (inst B [y])) :
    Ty (ident A x y :: Γ) (fiber A B x u y t) (fiber A B x u z b) := by
  have I := idT h.tyA h.pt (same i.1)
  have E := (h.push I).moveTr (wkM I.1 i) (vz I.1)
  rw [← wInst] at E
  exact relident (ok (wk I.1 h.tyA)) (wk I.1 (sub h.fam i)) E (wkM I.1 k)

theorem codes (i : Tm Γ y z A) (k : Tm Γ t b (inst B [y])) :
    Ty Γ (code A B x u y t) (code A B x u z b) :=
  relsigma (ok h.tyA) (relident (ok h.tyA) h.tyA h.pt i) (h.fiberRel i k)

omit h in

theorem plugFiber (A B x u y t p : Expr) :
    inst (fiber A B x u y t) [p] = ident (inst B [y]) (tr A B x y p u) t := by
  unfold fiber
  cleanSub

theorem packed (i : M Γ y A) (j : M Γ p (ident A x y)) (k : M Γ t (inst B [y]))
    (l : M Γ q (ident (inst B [y]) (tr A B x y p u) t)) :
    M Γ (pack A B x u y p t q) (code A B x u y t) :=
  relpair (ok h.tyA) (idT h.tyA h.pt i) (h.fiberRel i k) j (by rw [plugFiber]; exact l)

theorem zeroQ : M Γ (refl (inst B [x]) u)
    (ident (inst B [x]) (tr A B x x (refl A x) u) u) :=
  changeM (rev (relident (ok h.tyA) h.here (trBeta h.tyA h.fam h.pt h.val) h.val)) (rf h.here h.val)

theorem zeroC : M Γ (origin A B x u) (code A B x u x u) :=
  h.packed h.pt (rf h.tyA h.pt) h.val h.zeroQ

theorem outEq (i : M Γ y A) (k : M Γ t (inst B [y])) :
    Ty Γ (out A B x u (pair A B y t)) (code A B x u y t) := by
  have e := first h.tyA h.fam i k
  exact h.codes e (changeM (rev (sub h.fam e)) (second h.tyA h.fam i k))

theorem output (i : M Γ w (sigma A B)) : Y Γ (out A B x u w) :=
  h.codes (relfst (ok h.tyA) h.tyA h.fam i) (relsnd (ok h.tyA) h.tyA h.fam i)

theorem encodeRel (i : Tm Γ w z (sigma A B)) (j : Tm Γ r a (line A B x u w)) :
    Tm Γ (encode A B x u w r) (encode A B x u z a) (out A B x u w) := by
  have hd := (h.raise h.total h.start).output (endpoint h.total h.start)
  have H := relbased (ok h.total) h.total h.start hd (d := origin A B x u) (d' := origin A B x u)
    (by cleanSub; exact changeM (rev (h.outEq h.pt h.val)) h.zeroC) i j
  exact ret H (by cleanSub)

theorem encodeBeta :
    Tm Γ (encode A B x u (pair A B x u) (refl (sigma A B) (pair A B x u)))
      (origin A B x u) (code A B x u x u) := by
  have hd := (h.raise h.total h.start).output (endpoint h.total h.start)
  apply changeM (h.outEq h.pt h.val)
  have H := Jbeta h.total h.start hd (u := origin A B x u)
    (by cleanSub; exact changeM (rev (h.outEq h.pt h.val)) h.zeroC)
  exact ret H (by cleanSub)

theorem targets (i : Tm Γ y z A) (k : Tm Γ t b (inst B [y])) :
    Ty Γ (target A B x u y t) (target A B x u z b) :=
  relident (ok h.tyA) h.total h.start (relpair (ok h.tyA) h.tyA h.fam i k)

theorem alongBase : M Γ (refl (sigma A B) (pair A B x u))
    (target A B x u x (tr A B x x (refl A x) u)) :=
  changeM (rev (h.targets h.pt (trBeta h.tyA h.fam h.pt h.val))) (rf h.total h.start)

theorem alongRel (i : Tm Γ y z A) (j : Tm Γ p a (ident A x y)) :
    Tm Γ (along A B x u y p) (along A B x u z a)
      (target A B x u y (tr A B x y p u)) := by
  have H := h.raise h.tyA h.pt
  have I := endpoint h.tyA h.pt
  have hd := H.targets I (H.moveTr I (edge h.tyA h.pt))
  have L := relbased (ok h.tyA) h.tyA h.pt hd
    (d := refl (sigma A B) (pair A B x u)) (d' := refl (sigma A B) (pair A B x u))
    (by cleanSub; exact h.alongBase) i j
  exact ret L (by cleanSub)

theorem alongBeta :
    Tm Γ (along A B x u x (refl A x)) (refl (sigma A B) (pair A B x u))
      (target A B x u x (tr A B x x (refl A x) u)) := by
  have H := h.raise h.tyA h.pt
  have I := endpoint h.tyA h.pt
  have hd := H.targets I (H.moveTr I (edge h.tyA h.pt))
  have L := Jbeta h.tyA h.pt hd (u := refl (sigma A B) (pair A B x u))
    (by cleanSub; exact h.alongBase)
  exact ret L (by cleanSub)

theorem joinRel (i : Tm Γ y z A) (j : Tm Γ p a (ident A x y))
    (k : Tm Γ t b (inst B [y])) (l : Tm Γ q d (ident (inst B [y]) (tr A B x y p u) t)) :
    Tm Γ (joinPath A B x u y p t q) (joinPath A B x u z a b d) (target A B x u y t) := by
  have I := sub h.fam (same i.1)
  have J := same (h.moveTr i j).1
  have K' : Tm (JCtx Γ (inst B [y]) (tr A B x y p u)) (up 2 y) (up 2 z) (up 2 A) := by
    rw [upMore 1,upMore 1,upMore 1]
    exact wkM (slot I J).1 (wkM I.1 i)
  have hd := (h.raise I J).targets K' (by rw [← upInst]; exact endpoint I J)
  have L := relbased (ok h.tyA) (sub h.fam i) (h.moveTr i j) hd
    (d := along A B x u y p) (d' := along A B x u z a)
    (by cleanSub; exact h.alongRel i j) k l
  exact ret L (by cleanSub)

theorem joinBeta (i : M Γ y A) (j : M Γ p (ident A x y)) :
    Tm Γ (joinPath A B x u y p (tr A B x y p u) (refl (inst B [y]) (tr A B x y p u)))
      (along A B x u y p) (target A B x u y (tr A B x y p u)) := by
  have I := sub h.fam i
  have J := h.moveTr i j
  have hd := (h.raise I J).targets (liftM I J i) (by rw [← upInst]; exact endpoint I J)
  have L := Jbeta I J hd (u := along A B x u y p) (by cleanSub; exact h.alongRel i j)
  exact ret L (by cleanSub)

theorem decodeRel (i : Tm Γ y z A) (k : Tm Γ t b (inst B [y]))
    (j : Tm Γ c d (code A B x u y t)) :
    Tm Γ (decode A B x u y t c) (decode A B x u z b d) (target A B x u y t) := by
  have I := relident (ok h.tyA) h.tyA h.pt i
  have K := h.fiberRel i k
  have L := relsnd (ok h.tyA) I K j
  rw [plugFiber] at L
  exact h.joinRel i (relfst (ok h.tyA) I K j) k L

theorem unpack (i : M Γ y A) (j : M Γ p (ident A x y)) (k : M Γ t (inst B [y]))
    (l : M Γ q (ident (inst B [y]) (tr A B x y p u) t)) :
    Tm Γ (decode A B x u y t (pack A B x u y p t q))
      (joinPath A B x u y p t q) (target A B x u y t) := by
  have I := idT h.tyA h.pt i
  have K := h.fiberRel i k
  have L : M Γ q (inst (fiber A B x u y t) [p]) := by rw [plugFiber]; exact l
  have F := first I K j L
  have E := changeM (rev (sub K F)) (second I K j L)
  rw [plugFiber] at E
  exact h.joinRel i F k E

theorem decodeZero :
    Tm Γ (decode A B x u x u (origin A B x u)) (refl (sigma A B) (pair A B x u))
      (target A B x u x u) := by
  have R := rf h.tyA h.pt
  have E := trBeta h.tyA h.fam h.pt h.val
  have F := h.targets h.pt E
  have L := h.joinRel h.pt R E (relrefl (ok h.tyA) h.here E)
  exact chain (h.unpack h.pt R h.val h.zeroQ)
    (changeM F (chain (symM L) (chain (h.joinBeta h.pt R) h.alongBeta)))

theorem backType (i : M Γ w (sigma A B)) (j : M Γ r (line A B x u w)) :
    Y Γ (back A B x u w r) := by
  have I := relfst (ok h.tyA) h.tyA h.fam i
  have K := relsnd (ok h.tyA) h.tyA h.fam i
  have E := relident (ok h.tyA) h.total h.start (eta h.tyA h.fam i)
  exact idT (idT h.total h.start i) (changeM E (h.decodeRel I K (h.encodeRel i j))) j

theorem backZero :
    Holds Γ (back A B x u (pair A B x u) (refl (sigma A B) (pair A B x u))) := by
  have I := first h.tyA h.fam h.pt h.val
  have K := changeM (rev (sub h.fam I)) (second h.tyA h.fam h.pt h.val)
  have E := h.targets I K
  have L := h.decodeRel I K (changeM (rev (h.outEq h.pt h.val)) h.encodeBeta)
  exact path (idT h.total h.start h.start) (chain (changeM E L) h.decodeZero)

theorem backProof (i : M Γ w (sigma A B)) (j : M Γ r (line A B x u w)) :
    Holds Γ (back A B x u w r) := by
  have hd := (h.raise h.total h.start).backType (endpoint h.total h.start) (edge h.total h.start)
  have L := Jholds h.total h.start i j hd (by cleanSub; exact h.backZero)
  exact Eq.mp (congrArg (Holds Γ) (show _ = back A B x u w r from by cleanSub)) L

theorem forthType (i : M Γ y A) (j : M Γ p (ident A x y)) (k : M Γ t (inst B [y]))
    (l : M Γ q (ident (inst B [y]) (tr A B x y p u) t)) :
    Y Γ (forth A B x u y p t q) :=
  idT (h.codes i k)
    (changeM (h.outEq i k) (h.encodeRel (relpair (ok h.tyA) h.tyA h.fam i k) (h.joinRel i j k l)))
    (h.packed i j k l)

theorem forthZero :
    Holds Γ (forth A B x u x (refl A x) (tr A B x x (refl A x) u)
      (refl (inst B [x]) (tr A B x x (refl A x) u))) := by
  have R := rf h.tyA h.pt
  have E := trBeta h.tyA h.fam h.pt h.val
  have K := same E.1
  have W := relpair (ok h.tyA) h.tyA h.fam h.pt E
  have L := h.encodeRel W (chain (h.joinBeta h.pt R) h.alongBeta)
  have F := changeM (h.outEq h.pt K) L
  have G := changeM (rev (h.codes h.pt E)) h.encodeBeta
  have H := relpair (ok h.tyA) (idT h.tyA h.pt h.pt) (h.fiberRel h.pt E) R
    (b := refl (inst B [x]) (tr A B x x (refl A x) u)) (b' := refl (inst B [x]) u)
    (by rw [plugFiber]; exact relrefl (ok h.tyA) h.here E)
  exact path (h.codes h.pt K) (chain (chain F G) (symM H))

/-- The code composite at reflexivity in the fiber, by induction on the base path. -/

theorem forthFirst (i : M Γ y A) (j : M Γ p (ident A x y)) :
    Holds Γ (forth A B x u y p (tr A B x y p u) (refl (inst B [y]) (tr A B x y p u))) := by
  have H := h.raise h.tyA h.pt
  have I := endpoint h.tyA h.pt
  have J := edge h.tyA h.pt
  have K := H.moveTr I J
  have hd := H.forthType I J K (rf (sub H.fam I) K)
  have L := Jholds h.tyA h.pt i j hd (by cleanSub; exact h.forthZero)
  rw [inst] at L
  simpa only [s_forth, subrefl, subInst, subtr, sub2, subB, subVar, env0, env1] using L

omit h in

theorem upTr (A B x y p u : Expr) : up 2 (tr A B x y p u) = tr (up 2 A) (under 1 2 B) (up 2 x) (up 2 y) (up 2 p) (up 2 u) := by
  have one (A B x y p u : Expr) : up 1 (tr A B x y p u) = tr (up 1 A) (under 1 1 B) (up 1 x) (up 1 y) (up 1 p) (up 1 u) := by
    simpa only [shiftB,shiftVar] using subtr (fun i => var (i+1)) A B x y p u
  simp only [upMore 1,underMore 1,one]

theorem forthProof (i : M Γ y A) (j : M Γ p (ident A x y)) (k : M Γ t (inst B [y]))
    (l : M Γ q (ident (inst B [y]) (tr A B x y p u) t)) :
    Holds Γ (forth A B x u y p t q) := by
  have I := sub h.fam i
  have J := h.moveTr i j
  have H := h.raise I J
  have K := endpoint I J
  have L := edge I J
  rw [upInst] at K
  have M' := liftM I J j
  have hd := H.forthType (liftM I J i) M' K (by
    rw [upInst,upTr] at L
    exact L)
  have G := Jholds I J k l hd (by cleanSub; exact h.forthFirst i j)
  rw [inst] at G
  simpa only [s_forth, sub2, subB, subVar, env0, env1] using G

theorem encodeRelPair (i : M Γ y A) (k : M Γ t (inst B [y])) (j : Tm Γ r a (target A B x u y t)) :
    Tm Γ (encode A B x u (pair A B y t) r) (encode A B x u (pair A B y t) a) (code A B x u y t) :=
  changeM (h.outEq i k) (h.encodeRel (relpair (ok h.tyA) h.tyA h.fam i k) j)

omit h in

theorem retEval (i : Tm Γ a b D) (j : b = c) : Tm Γ a c D := j ▸ i

theorem forthAll (i : M Γ y A) (k : M Γ t (inst B [y])) (j : M Γ c (code A B x u y t)) :
    Holds Γ (ident (code A B x u y t)
      (encode A B x u (pair A B y t) (decode A B x u y t c)) c) := by
  have I := idT h.tyA h.pt i
  have K := h.fiberRel i k
  have F := relfst (ok h.tyA) I K j
  have S := relsnd (ok h.tyA) I K j
  rw [plugFiber] at S
  exact via (h.codes i k) (h.encodeRelPair i k (h.decodeRel i k j)) (symM (eta I K j))
    (h.forthProof i F k S)

omit h in

theorem beta (i : Y Γ P) (k : Y Γ Q) (j : M (P :: Γ) b (up 1 Q)) (l : M Γ a P) :
    Tm Γ (ev P Q (lam P (up 1 Q) b) a) (inst b [a]) Q := by
  have E := computation (.beta P (up 1 Q) b a) (ok i)
    (Fin.cases i.1 (Fin.cases (wk i.1 k).1 (Fin.cases j.1 (Fin.cases l.1 (fun i => Fin.elim0 i)))))
  rw [dropUp] at E
  exact E

theorem projBody : M (sigma A B :: Γ) (fst (up 1 A) (under 1 1 B) (var 0)) (up 1 A) :=
  relfst (ok (wk h.total.1 h.tyA)) (wk h.total.1 h.tyA) (wkB h.total.1 h.fam) (vz h.total.1)

theorem projT : M Γ (proj A B) (arr (sigma A B) A) :=
  rellam (ok h.total) h.total (wk h.total.1 h.tyA) h.projBody

theorem projEq (i : M Γ w (sigma A B)) :
    Tm Γ (ev (sigma A B) A (proj A B) w) (fst A B w) A :=
  retEval (beta h.total h.tyA h.projBody i) (by cleanSub)

theorem projStart :
    Tm Γ (ev (sigma A B) A (proj A B) (pair A B x u)) x A :=
  chain (h.projEq h.start) (first h.tyA h.fam h.pt h.val)

theorem projType (i : M Γ w (sigma A B)) (j : M Γ r (line A B x u w)) :
    Y Γ (checkProj A B x u w r) := by
  have F := relfst (ok h.tyA) h.tyA h.fam i
  have S := relsnd (ok h.tyA) h.tyA h.fam i
  have I := idT h.tyA h.pt F
  exact idT I (relfst (ok h.tyA) I (h.fiberRel F S) (h.encodeRel i j))
    (changeM (relident (ok h.tyA) h.tyA h.projStart (h.projEq i))
      (apRel h.total h.tyA h.projT h.start i j))

theorem projZero :
    Holds Γ (checkProj A B x u (pair A B x u) (refl (sigma A B) (pair A B x u))) := by
  have F := first h.tyA h.fam h.pt h.val
  have S := changeM (rev (sub h.fam F)) (second h.tyA h.fam h.pt h.val)
  have E := relident (ok h.tyA) h.tyA h.pt F
  have I := idT h.tyA h.pt h.pt
  have K := h.fiberRel h.pt h.val
  have R := rf h.tyA h.pt
  have Q' : M Γ (refl (inst B [x]) u) (inst (fiber A B x u x u) [refl A x]) := by
    rw [plugFiber]; exact h.zeroQ
  have L := relfst (ok h.tyA) E (h.fiberRel F S) (changeM (rev (h.outEq h.pt h.val)) h.encodeBeta)
  have U := chain (changeM E L) (first I K R Q')
  have V := chain (changeM (relident (ok h.tyA) h.tyA h.projStart h.projStart)
    (apBeta h.total h.tyA h.projT h.start))
    (changeM (relident (ok h.tyA) h.tyA h.projStart h.projStart)
      (relrefl (ok h.tyA) h.tyA h.projStart))
  exact path (same E.1) (changeM (rev E) (chain U (symM V)))

theorem projProof (i : M Γ w (sigma A B)) (j : M Γ r (line A B x u w)) :
    Holds Γ (checkProj A B x u w r) := by
  have hd := (h.raise h.total h.start).projType (endpoint h.total h.start) (edge h.total h.start)
  have L := Jholds h.total h.start i j hd (by cleanSub; exact h.projZero)
  rw [inst] at L
  simpa only [s_checkProj, sub2, subB, subVar, env0, env1] using L

end Base

def forward (A B x u y t : Expr) :=
  lam (target A B x u y t) (up 1 (code A B x u y t))
    (encode (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 (pair A B y t)) (var 0))

def backward (A B x u y t : Expr) :=
  lam (code A B x u y t) (up 1 (target A B x u y t))
    (decode (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) (var 0))

theorem w_target (A B x u y t : Expr) :
    up 1 (target A B x u y t) = target (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) := by
  simpa only [shiftB,shiftVar] using s_target (fun i => var (i+1)) A B x u y t

theorem w_forward (A B x u y t : Expr) :
    up 1 (forward A B x u y t) = forward (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) := by
  rw [← shiftVar]
  simp only [forward,s_lam,s_target,s_code,s_encode,comm01,comm11,subVar,liftZero,s_pair,shiftB,shiftVar,w_pair]

theorem w_backward (A B x u y t : Expr) :
    up 1 (backward A B x u y t) = backward (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) := by
  rw [← shiftVar]
  simp only [backward,s_lam,s_target,s_code,s_decode,comm01,comm11,subVar,liftZero,shiftB,shiftVar]

theorem bindVia (i : Y Γ P) (k : Y (P :: Γ) Q)
    (l : Tm (P :: Γ) a b Q) (m : Tm (P :: Γ) c d Q)
    (j : Holds (P :: Γ) (ident Q b d)) : Holds Γ (pi P (ident Q a c)) := by
  obtain ⟨s,hs⟩ := via k l m j
  exact ⟨_,(rellam (ok i) i (idT k (same l.1) (same m.1)) (same hs)).1⟩

namespace Base
variable (h : Base Γ A B x u) (k : Base Γ A B y t)
include h k

theorem domain : Y Γ (target A B x u y t) := h.targets k.pt k.val

theorem rangeT : Y Γ (code A B x u y t) := h.codes k.pt k.val

theorem fBody : M (target A B x u y t :: Γ)
    (encode (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 (pair A B y t)) (var 0))
    (up 1 (code A B x u y t)) := by
  have P' := h.domain k
  have K := k.push P'
  have V := vz P'.1
  rw [w_target] at V
  rw [w_code,w_pair]
  exact (h.push P').encodeRelPair K.pt K.val V

theorem gBody : M (code A B x u y t :: Γ)
    (decode (up 1 A) (under 1 1 B) (up 1 x) (up 1 u) (up 1 y) (up 1 t) (var 0))
    (up 1 (target A B x u y t)) := by
  have Q' := h.rangeT k
  have K := k.push Q'
  have V := vz Q'.1
  rw [w_code] at V
  rw [w_target]
  exact (h.push Q').decodeRel K.pt K.val V

theorem fEval (i : Tm Γ r a (target A B x u y t)) :
    Tm Γ (ev (target A B x u y t) (code A B x u y t) (forward A B x u y t) r)
      (encode A B x u (pair A B y t) a) (code A B x u y t) :=
  chain (retEval (beta (h.domain k) (h.rangeT k) (h.fBody k) (same i.1)) (by cleanSub))
    (h.encodeRelPair k.pt k.val i)

theorem gEval (i : Tm Γ c d (code A B x u y t)) :
    Tm Γ (ev (code A B x u y t) (target A B x u y t) (backward A B x u y t) c)
      (decode A B x u y t d) (target A B x u y t) :=
  chain (retEval (beta (h.rangeT k) (h.domain k) (h.gBody k) (same i.1)) (by cleanSub))
    (h.decodeRel k.pt k.val i)

theorem leftH : Holds Γ (roundTrip (target A B x u y t) (code A B x u y t)
    (forward A B x u y t) (backward A B x u y t)) := by
  have I := h.domain k
  have H := h.push I
  have K := k.push I
  have V := vz I.1
  rw [w_target] at V
  have E := H.gEval K (H.fEval K V)
  have F := first H.tyA H.fam K.pt K.val
  have S := changeM (rev (sub H.fam F)) (second H.tyA H.fam K.pt K.val)
  have L := H.decodeRel F S (H.encodeRel K.start V)
  have U := changeM (H.targets F S) L
  unfold roundTrip
  rw [w_target,w_code,w_forward,w_backward]
  exact bindVia I (H.domain K) (chain E (symM U)) V (H.backProof K.start V)

theorem rightH : Holds Γ (roundTrip (code A B x u y t) (target A B x u y t)
    (backward A B x u y t) (forward A B x u y t)) := by
  have I := h.rangeT k
  have H := h.push I
  have K := k.push I
  have V := vz I.1
  rw [w_code] at V
  unfold roundTrip
  rw [w_target,w_code,w_forward,w_backward]
  exact bindVia I (H.rangeT K) (H.fEval K (H.gEval K V)) V (H.forthAll K.pt K.val V)

theorem agreement : Holds Γ (agrees A B x u y t (forward A B x u y t)) := by
  have I := h.domain k
  have H := h.push I
  have K := k.push I
  have V := vz I.1
  rw [w_target] at V
  have F := first H.tyA H.fam K.pt K.val
  have S := changeM (rev (sub H.fam F)) (second H.tyA H.fam K.pt K.val)
  have E := relident (ok H.tyA) H.tyA H.pt F
  have L := relfst (ok H.tyA) E (H.fiberRel F S) (H.encodeRel K.start V)
  have U := relfst (ok H.tyA) (idT H.tyA H.pt K.pt) (H.fiberRel K.pt K.val) (H.fEval K V)
  have R := changeM (relident (ok H.tyA) H.tyA H.projStart K.projStart)
    (apRel H.total H.tyA H.projT H.start K.start V)
  obtain ⟨s,hs⟩ := H.projProof K.start V
  have J := changeM (relident (ok H.tyA) E L (changeM (rev E) R)) (same hs)
  simp only [agrees, w_fiber, w_code, w_forward, w_proj, upId, w_sigma, w_pair]
  exact bindVia I (same E.2.1) U R ⟨_,J.1⟩
end Base

theorem pairPathsThm : pairPaths := by
  intro Γ A B x u y t hA hB hx hu hy ht
  have H : Base Γ A B x u := ⟨same hA,same hB,same hx,same hu⟩
  have K : Base Γ A B y t := ⟨same hA,same hB,same hy,same ht⟩
  exact ⟨forward A B x u y t, backward A B x u y t,
    (rellam (ok H.tyA) (H.domain K) (wk (H.domain K).1 (H.rangeT K)) (H.fBody K)).1,
    (rellam (ok H.tyA) (H.rangeT K) (wk (H.rangeT K).1 (H.domain K)) (H.gBody K)).1,
    H.leftH K,H.rightH K,H.agreement K⟩
end PC2D1.FND04.TheoryT.D03_01
