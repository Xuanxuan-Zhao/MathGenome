import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.IdToEquiv
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_02

namespace PC2D1.FND04.TheoryT.IdToEquiv
open Judgment Expr Syntax LiftT C04_01 C04_02 PathOps D03_01 D03_02
open Classical (choice)
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/- Build the same terms in both calculi. Stability under variable renamings
lets us introduce variables without using full T substitution in the fragment. -/
class Includes (R : Rules) : Prop where
  form : ∀ {h}, fragment.formation h → R.formation h
  comp : ∀ {l}, fragment.computation l → R.computation l

instance : Includes base := ⟨fun _ => trivial, fun _ => trivial⟩
instance : Includes fragment := ⟨fun h => h, fun h => h⟩

variable {R : Rules} {Γ Δ : Ctx} {σ : Nat → Expr}
  {A B C D x y a b f g p q z u t v : Expr}

structure Emb (R : Rules) (Γ Δ : Ctx) (σ : Nat → Expr) : Prop where
  ren : Ren Γ Δ σ
  good : Provable R (valid Δ)

def S (R : Rules) (Γ : Ctx) (e : Expr) (c : Option Expr) :=
  ∀ ⦃Δ σ⦄, Emb R Γ Δ σ → Provable R (has Δ (subst σ e) (c.map (subst σ)))
abbrev U (R : Rules) (Γ : Ctx) (A : Expr) := S R Γ A none
abbrev E (R : Rules) (Γ : Ctx) (x A : Expr) := S R Γ x (some A)
def EqS (R : Rules) (Γ : Ctx) (x y : Expr) (c : Option Expr) :=
  ∀ ⦃Δ σ⦄, Emb R Γ Δ σ → Provable R (equal Δ (subst σ x) (subst σ y) (c.map (subst σ)))

theorem stable {c} (h : T (has Γ x c)) : S base Γ x c :=
  fun {_ _} r => (LiftT.transport renClosed (.root r.ren)).has h

theorem forget {j} (h : Provable R j) (no : ∀ ps k, ¬ R.extension ps k) : T j := by
  obtain ⟨d⟩ := h
  induction d with
  | empty => exact ⟨.empty⟩
  | extend _ _ i j => exact ⟨.extend (choice i) (choice j)⟩
  | lookup _ h i => exact ⟨.lookup (choice i) h⟩
  | form _ f _ _ i l => exact ⟨.form trivial f (choice i) (fun k => choice (l k))⟩
  | compute _ f _ _ i l => exact ⟨.compute trivial f (choice i) (fun k => choice (l k))⟩
  | congr _ f g n _ _ _ _ i l m o =>
    exact ⟨.congr trivial f g n (choice i) (fun k => choice (l k))
      (fun k => choice (m k)) (fun k => choice (o k))⟩
  | reflexive _ i => exact ⟨.reflexive (choice i)⟩
  | symmetric _ i => exact ⟨.symmetric (choice i)⟩
  | transitive _ _ i j => exact ⟨.transitive (choice i) (choice j)⟩
  | convert _ _ i j => exact ⟨.convert (choice i) (choice j)⟩
  | convertEq _ _ i j => exact ⟨.convertEq (choice i) (choice j)⟩
  | additional h => exact False.elim (no _ _ h)

class Plain (R : Rules) : Prop extends Includes R where
  no : ∀ ps k, ¬ R.extension ps k
instance : Plain base := { no := fun _ _ h => h }
instance : Plain fragment := { no := fun _ _ h => h }

variable [Plain R]

theorem Emb.step (r : Emb R Γ Δ σ) (h : U R Γ A) :
    Emb R (A :: Γ) (subst σ A :: Δ) (liftSub σ) :=
  ⟨renClosed.extend r.ren (forget (h r) Plain.no), ⟨.extend (choice r.good) (choice (h r))⟩⟩

theorem Emb.tail (r : Emb R (A :: Γ) Δ σ) : Emb R Γ Δ (fun i => σ (i+1)) := by
  refine ⟨⟨r.ren.1, ?_⟩,r.good⟩
  intro i B h
  obtain ⟨j,C,k,l,m⟩ := r.ren.2 (i := i+1) (A := B) h
  rw [upMore (i+1), up, sr] at m
  exact ⟨j,C,k,l,m⟩

theorem realize {c} (w : Provable R (valid Γ)) (h : S R Γ x c) : Provable R (has Γ x c) := by
  have r : Emb R Γ Γ var := ⟨⟨forget w Plain.no, fun {i B} e => ⟨i,B,e,rfl,varSub _⟩⟩,w⟩
  cases c <;> simpa only [varSub,Option.map] using h r

theorem W (C : Expr) (d : U R Γ A) : U R (C :: Γ) (up 1 A) := by
  intro Δ σ r
  rw [up,sr]
  exact d r.tail

theorem L (C : Expr) (d : E R Γ x A) : E R (C :: Γ) (up 1 x) (up 1 A) := by
  intro Δ σ r
  simp only [Option.map,up,sr]
  exact d r.tail

theorem V (_d : U R Γ A) : E R (A :: Γ) (var 0) (up 1 A) := by
  intro Δ σ r
  obtain ⟨j,C,k,l,m⟩ := r.ren.2 (i := 0) (A := A) rfl
  change Provable R (tm Δ (σ 0) (subst σ (up (0+1) A)))
  rw [l,m]
  exact ⟨.lookup (choice r.good) k⟩

theorem subTwo (σ : Nat → Expr) (D p y : Expr) :
    subst σ (inst D [p,y]) = inst (subst (liftSub (liftSub σ)) D) [subst σ p,subst σ y] :=
  exchangeAux σ D [p,y]

theorem formS {h xs e c} (okh : fragment.formation h) (f : Form h xs e c)
    (d : ∀ ⦃Δ σ⦄, Emb R Γ Δ σ → ∀ i : Fin (xs.map (argSub σ)).length,
      Deriv R (Arg.check Δ (xs.map (argSub σ))[i])) : S R Γ e c :=
  fun {_ _} r => ⟨.form (Includes.form okh) (mapForm _ f) (choice r.good) (d r)⟩

theorem lawS {l xs e e' c} (okl : fragment.computation l) (f : Compute l xs e e' c)
    (d : ∀ ⦃Δ σ⦄, Emb R Γ Δ σ → ∀ i : Fin (xs.map (argSub σ)).length,
      Deriv R (Arg.check Δ (xs.map (argSub σ))[i])) : EqS R Γ e e' c :=
  fun {_ _} r => ⟨.compute (Includes.comp okl) (mapCompute _ f) (choice r.good) (d r)⟩

theorem univS  :
    U R Γ univ :=
  formS (h := .univ) trivial (.univ ) fun {_ _} _r =>
    (fun i => Fin.elim0 i)

theorem elS (ha : E R Γ a univ) :
    U R Γ (el a) :=
  formS (h := .el) trivial (.el a) fun {_ _} r =>
    (Fin.cases (choice (ha r))
      (fun i => Fin.elim0 i))

theorem piS (hA : U R Γ A) (hB : U R (A :: Γ) B) :
    U R Γ (pi A B) :=
  formS (h := .pi) trivial (.pi A B) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (fun i => Fin.elim0 i)))

theorem sigmaS (hA : U R Γ A) (hB : U R (A :: Γ) B) :
    U R Γ (sigma A B) :=
  formS (h := .sigma) trivial (.sigma A B) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (fun i => Fin.elim0 i)))

theorem identS (hA : U R Γ A) (hx : E R Γ x A) (hy : E R Γ y A) :
    U R Γ (ident A x y) :=
  formS (h := .ident) trivial (.ident A x y) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hx r))
      (Fin.cases (choice (hy r))
      (fun i => Fin.elim0 i))))

theorem reflS (hA : U R Γ A) (hx : E R Γ x A) :
    E R Γ (refl A x) (ident A x x) :=
  formS (h := .refl) trivial (.refl A x) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hx r))
      (fun i => Fin.elim0 i)))

theorem lamS (hA : U R Γ A) (hB : U R (A :: Γ) B) (ht : E R (A :: Γ) t B) :
    E R Γ (lam A B t) (pi A B) :=
  formS (h := .lam) trivial (.lam A B t) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (Fin.cases (choice (ht (r.step hA)))
      (fun i => Fin.elim0 i))))

theorem pairS (hA : U R Γ A) (hB : U R (A :: Γ) B) (hx : E R Γ x A) (ht : E R Γ t (inst B [x])) :
    E R Γ (pair A B x t) (sigma A B) :=
  formS (h := .pair) trivial (.pair A B x t) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (Fin.cases (choice (hx r))
      (Fin.cases (choice (ht r))
      (fun i => Fin.elim0 i)))))

theorem fstS (hA : U R Γ A) (hB : U R (A :: Γ) B) (hz : E R Γ z (sigma A B)) :
    E R Γ (fst A B z) A :=
  formS (h := .fst) trivial (.fst A B z) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (Fin.cases (choice (hz r))
      (fun i => Fin.elim0 i))))

theorem sndS (hA : U R Γ A) (hB : U R (A :: Γ) B) (hz : E R Γ z (sigma A B)) :
    E R Γ (snd A B z) (inst B [fst A B z]) :=
  formS (h := .snd) trivial (.snd A B z) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (Fin.cases (choice (hz r))
      (fun i => Fin.elim0 i))))

theorem appS (hA : U R Γ A) (hB : U R (A :: Γ) B) (hf : E R Γ f (pi A B)) (hx : E R Γ x A) :
    E R Γ (app A B f x) (inst B [x]) :=
  formS (h := .app) trivial (.app A B f x) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (Fin.cases (choice (hf r))
      (Fin.cases (choice (hx r))
      (fun i => Fin.elim0 i)))))

theorem basedS (hA : U R Γ A) (hx : E R Γ x A) (hD : U R (JCtx Γ A x) D) (ht : E R Γ t (inst D [refl A x,x])) (hy : E R Γ y A) (hp : E R Γ p (ident A x y)) :
    E R Γ (based A x D t y p) (inst D [p,y]) :=
  formS (h := .based) trivial (.based A x D t y p) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hx r))
      (Fin.cases (choice (hD ((r.step hA).step (identS (W A hA) (L A hx) (V hA)))))
      (Fin.cases (choice (ht r))
      (Fin.cases (choice (hy r))
      (Fin.cases (choice (hp r))
      (fun i => Fin.elim0 i)))))))

theorem betaS (hA : U R Γ A) (hB : U R (A :: Γ) B) (ht : E R (A :: Γ) t B) (hx : E R Γ x A) :
    EqS R Γ (app A B (lam A B t) x) (inst t [x]) (some (inst B [x])) :=
  lawS (l := .beta) trivial (.beta A B t x) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (Fin.cases (choice (ht (r.step hA)))
      (Fin.cases (choice (hx r))
      (fun i => Fin.elim0 i)))))

theorem pairEtaS (hA : U R Γ A) (hB : U R (A :: Γ) B) (hz : E R Γ z (sigma A B)) :
    EqS R Γ (pair A B (fst A B z) (snd A B z)) z (some (sigma A B)) :=
  lawS (l := .pairEta) trivial (.pairEta A B z) fun {_ _} r =>
    (Fin.cases (choice (hA r))
      (Fin.cases (choice (hB (r.step hA)))
      (Fin.cases (choice (hz r))
      (fun i => Fin.elim0 i))))

theorem identCong (d : U R Γ A) (i : E R Γ x A) (j : E R Γ y A)
    (m : E R Γ a A) (n : E R Γ b A) (l : EqS R Γ x y (some A)) (k : EqS R Γ a b (some A)) :
    EqS R Γ (ident A x a) (ident A y b) none := by
  intro Δ σ r
  exact ⟨.congr (Includes.form (h := .ident) trivial)
    (mapForm σ (.ident A x a)) (mapForm σ (.ident A y b)) rfl (choice r.good)
    (Fin.cases (choice (d r)) (Fin.cases (choice (i r)) (Fin.cases (choice (m r)) (fun i => Fin.elim0 i))))
    (Fin.cases (choice (d r)) (Fin.cases (choice (j r)) (Fin.cases (choice (n r)) (fun i => Fin.elim0 i))))
    (Fin.cases (.reflexive (choice (d r))) (Fin.cases (choice (l r)) (Fin.cases (choice (k r)) (fun i => Fin.elim0 i))))⟩

theorem eqSelf (i : E R Γ x A) : EqS R Γ x x (some A) :=
  fun {_ _} r => ⟨.reflexive (choice (i r))⟩
theorem castS (i : E R Γ x A) (h : EqS R Γ A B none) : E R Γ x B :=
  fun {_ _} r => ⟨.convert (choice (i r)) (choice (h r))⟩
theorem symS {c} (h : EqS R Γ x y c) : EqS R Γ y x c :=
  fun {_ _} r => ⟨.symmetric (choice (h r))⟩

theorem arrS (d : U R Γ A) (e : U R Γ B) : U R Γ (arr A B) := piS d (W A e)
theorem oneS (d : U R Γ A) : E R Γ (oneMap A) (arr A A) := lamS d (W A d) (V d)
theorem evS (d : U R Γ A) (e : U R Γ B) (i : E R Γ f (arr A B)) (m : E R Γ x A) :
    E R Γ (ev A B f x) B := by
  simpa only [dropUp, ev] using appS d (W A e) i m
theorem wfS (C : Expr) (i : E R Γ f (arr A B)) :
    E R (C :: Γ) (up 1 f) (arr (up 1 A) (up 1 B)) := by
  rw [← upArr]; exact L C i

theorem fibS (d : U R Γ A) (e : U R Γ B) (i : E R Γ f (arr A B)) (n : E R Γ y B) :
    U R (A :: Γ) (fib A B f y) :=
  identS (W A e) (evS (W A d) (W A e) (wfS A i) (V d)) (L A n)
theorem pathS (d : U R Γ A) (i : E R Γ x A) : U R (A :: Γ) (paths A x) :=
  identS (W A d) (L A i) (V d)
theorem contractionsS (d : U R Γ A) : U R (A :: Γ) (contractions A) :=
  piS (W A d) (pathS (W A d) (V d))
theorem overS (d : U R Γ A) (e : U R Γ B) (i : E R Γ f (arr A B)) :
    U R (B :: Γ) (over A B f) := by
  have D := W B d
  have F := sigmaS D (fibS D (W B e) (wfS B i) (V e))
  exact sigmaS F (contractionsS F)
theorem equivS (d : U R Γ A) (e : U R Γ B) (i : E R Γ f (arr A B)) :
    U R Γ (isEquiv A B f) := piS e (overS d e i)
theorem eqFamS (d : U R Γ A) (e : U R Γ B) : U R (arr A B :: Γ) (eqFam A B) := by
  have h := V (arrS d e)
  rw [upArr] at h
  exact equivS (W _ d) (W _ e) h
theorem eqTyS (d : U R Γ A) (e : U R Γ B) : U R Γ (equivTy A B) :=
  sigmaS (arrS d e) (eqFamS d e)

theorem sOne (σ : Nat → Expr) (A : Expr) : subst σ (oneMap A) = oneMap (subst σ A) := by
  simp only [oneMap,s_lam,comm01,subVar,liftZero]
theorem wOne (A : Expr) : up 1 (oneMap A) = oneMap (up 1 A) := by
  simpa only [shiftVar] using sOne (fun i => var (i+1)) A
theorem sSing (σ : Nat → Expr) (A y : Expr) :
    subst σ (singletonTy A y) = singletonTy (subst σ A) (subst σ y) := by
  simp only [singletonTy,s_sigma,subfib,sOne]
theorem sCent (σ : Nat → Expr) (A y : Expr) :
    subst σ (center A y) = center (subst σ A) (subst σ y) := by
  simp only [center,s_pair,subfib,sOne,subrefl]
theorem wSing (A y : Expr) : up 1 (singletonTy A y) = singletonTy (up 1 A) (up 1 y) := by
  simpa only [shiftVar] using sSing (fun i => var (i+1)) A y
theorem wCent (A y : Expr) : up 1 (center A y) = center (up 1 A) (up 1 y) := by
  simpa only [shiftVar] using sCent (fun i => var (i+1)) A y

theorem singS (d : U R Γ A) (n : E R Γ y A) : U R Γ (singletonTy A y) :=
  sigmaS d (fibS d d (oneS d) n)
theorem fibId (d : U R Γ A) (m : E R Γ x A) (n : E R Γ y A) :
    EqS R Γ (inst (fib A A (oneMap A) y) [x]) (ident A x y) none := by
  rw [famEval]
  have h := betaS d (W A d) (V d) m
  rw [dropUp] at h
  exact identCong d (evS d d (oneS d) m) m n n h (eqSelf n)
theorem centerS (d : U R Γ A) (n : E R Γ y A) : E R Γ (center A y) (singletonTy A y) :=
  pairS d (fibS d d (oneS d) n) n (castS (reflS d n) (symS (fibId d n n)))
theorem toPairS (d : U R Γ A) (m : E R Γ x A) (n : E R Γ y A) (s : E R Γ p (ident A x y)) :
    U R Γ (toPair A x y p) :=
  identS (singS d n) (centerS d n) (pairS d (fibS d d (oneS d) n) m (castS s (symS (fibId d m n))))

theorem instJoin (A x p y : Expr) :
    inst (toPair (up 2 A) (up 2 x) (var 1) (var 0)) [p,y] = toPair A x y p := by
  simp only [inst,toPair,subId,sSing,sCent,s_pair,subfib,sOne,sub2,subVar,env0,env1]

theorem joinS (d : U R Γ A) (m : E R Γ x A) (n : E R Γ y A) (s : E R Γ p (ident A x y)) :
    E R Γ (joinEnd A x y p) (toPair A x y p) := by
  have h := pathS d m
  have D := toPairS (W (paths A x) (W A d)) (L (paths A x) (L A m))
    (L (paths A x) (V d)) (V h)
  rw [← upMore,← upMore] at D
  change U R (JCtx Γ A x) (toPair (up 2 A) (up 2 x) (var 1) (var 0)) at D
  have l := basedS d m D (t := refl (singletonTy A x) (center A x))
    (by rw [instJoin]; exact reflS (singS d m) (centerS d m)) n s
  rw [instJoin] at l
  exact l

theorem arbitraryS (d : U R Γ A) (n : E R Γ y A) (i : E R Γ z (singletonTy A y)) :
    E R Γ (joinArbitrary A y z) (ident (singletonTy A y) (center A y) z) := by
  have F := fibS d d (oneS d) n
  have X := fstS d F i
  have P := sndS d F i
  have H := joinS d X n (castS P (fibId d X n))
  have c := centerS d n
  exact castS H (identCong (singS d n) c c (pairS d F X P) i (eqSelf c) (pairEtaS d F i))

theorem contractS (d : U R Γ A) (n : E R Γ y A) :
    E R Γ (contractEnd A y) (isContr (singletonTy A y)) := by
  have h := singS d n
  have c := centerS d n
  have z := V h
  rw [wSing] at z
  have b := arbitraryS (W _ d) (L _ n) z
  rw [← wSing,← wCent] at b
  apply pairS h (contractionsS h) c
  rw [show inst (contractions (singletonTy A y)) [center A y] =
    cone (singletonTy A y) (center A y) by
      simp only [inst,contractions,s_cone,dropOne,subVar,env0]]
  exact lamS h (pathS h c) b

theorem proofS (d : U R Γ A) : E R Γ (oneProof A) (isEquiv A A (oneMap A)) := by
  apply lamS d (overS d d (oneS d))
  rw [over,wOne]
  exact contractS (W A d) (V d)

theorem instFam (A B f : Expr) : inst (eqFam A B) [f] = isEquiv A B f := by
  simp only [inst,eqFam,s_isEquiv,dropOne,subVar,env0]
theorem oneEquivS (d : U R Γ A) : E R Γ (oneEquiv A) (equivTy A A) :=
  pairS (arrS d d) (eqFamS d d) (oneS d) (by rw [instFam]; exact proofS d)

theorem sArr (σ : Nat → Expr) (A B : Expr) :
    subst σ (arr A B) = arr (subst σ A) (subst σ B) := by simp only [arr,spi,comm01]
theorem sFam (σ : Nat → Expr) (A B : Expr) :
    subst (liftSub σ) (eqFam A B) = eqFam (subst σ A) (subst σ B) := by
  simp only [eqFam,s_isEquiv,comm01,subVar,liftZero]
theorem sEqTy (σ : Nat → Expr) (A B : Expr) :
    subst σ (equivTy A B) = equivTy (subst σ A) (subst σ B) := by
  simp only [equivTy,s_sigma,sArr,s_isEquiv,comm01,subVar,liftZero]
theorem sEl (σ : Nat → Expr) (a : Expr) : subst σ (el a) = el (subst σ a) := rfl
theorem sU (σ : Nat → Expr) : subst σ univ = univ := rfl
theorem sCodes (σ : Nat → Expr) (a b : Expr) :
    subst σ (equivCodes a b) = equivCodes (subst σ a) (subst σ b) := by
  simp only [equivCodes,sEqTy,sEl]
theorem wCodes (a b : Expr) :
    up 1 (equivCodes a b) = equivCodes (up 1 a) (up 1 b) := by
  simpa only [shiftVar] using sCodes (fun i => var (i+1)) a b
theorem codeInst (a p b : Expr) :
    inst (equivCodes (up 2 a) (var 1)) [p,b] = equivCodes a b := by
  simp only [inst,sCodes,sub2,subVar,env1]

theorem codeS (i : E R Γ a univ) (j : E R Γ b univ) : U R Γ (equivCodes a b) :=
  eqTyS (elS i) (elS j)
theorem motiveS (i : E R Γ a univ) :
    U R (JCtx Γ univ a) (equivCodes (up 2 a) (var 1)) := by
  rw [upMore 1]
  exact codeS (L _ (L univ i)) (L _ (V univS))
theorem byPathS (i : E R Γ a univ) (j : E R Γ b univ) (s : E R Γ p (codePath a b)) :
    E R Γ (byPath a b p) (equivCodes a b) := by
  have h := basedS univS i (motiveS i) (t := oneEquiv (el a))
    (by rw [codeInst]; exact oneEquivS (elS i)) j s
  rw [codeInst] at h
  exact h
theorem bodyS (i : E R Γ a univ) (j : E R Γ b univ) :
    E R (codePath a b :: Γ) (byPath (up 1 a) (up 1 b) (var 0)) (up 1 (equivCodes a b)) := by
  rw [wCodes]
  exact byPathS (L _ i) (L _ j) (V (identS univS i j))
theorem idS (i : E R Γ a univ) (j : E R Γ b univ) :
    E R Γ (idtoeqv a b) (arr (codePath a b) (equivCodes a b)) :=
  lamS (identS univS i j) (W _ (codeS i j)) (bodyS i j)
theorem uniS : U R Γ univalence := by
  have d : U R Γ univ := univS
  have i := L univ (V d)
  have j := V (W univ d)
  exact piS d (piS univS (equivS (identS univS i j) (codeS i j) (idS i j)))

theorem formation : Expected.formation :=
  ⟨realize ⟨.empty⟩ uniS, fun w => realize w uniS⟩

theorem sJoinEnd (σ : Nat → Expr) (A x y p : Expr) :
    subst σ (joinEnd A x y p) = joinEnd (subst σ A) (subst σ x) (subst σ y) (subst σ p) := by
  simp only [joinEnd,s_based,toPair,subId,sSing,sCent,s_pair,subfib,sOne,subrefl,
    comm02,subVar,liftZero,liftSucc]
  <;> rfl
theorem sContract (σ : Nat → Expr) (A y : Expr) :
    subst σ (contractEnd A y) = contractEnd (subst σ A) (subst σ y) := by
  simp only [contractEnd,s_pair,sSing,s_contractions,sCent,s_lam,s_paths,joinArbitrary,
    sJoinEnd,s_fst,s_snd,subfib,sOne,comm01,subVar,liftZero]
theorem sOneEq (σ : Nat → Expr) (A : Expr) :
    subst σ (oneEquiv A) = oneEquiv (subst σ A) := by
  simp only [oneEquiv,s_pair,sArr,sFam,sOne,oneProof,s_lam,s_over,sContract,comm01,subVar,liftZero]
theorem sBy (σ : Nat → Expr) (a b p : Expr) :
    subst σ (byPath a b p) = byPath (subst σ a) (subst σ b) (subst σ p) := by
  simp only [byPath,s_based,sU,sCodes,sOneEq,sEl,comm02,subVar]
  rfl
theorem sImage (σ : Nat → Expr) (a b p : Expr) :
    subst σ (image a b p) = image (subst σ a) (subst σ b) (subst σ p) := by
  simp only [image,subEv,codePath,subId,sU,sCodes,idtoeqv,s_lam,sBy,comm01,subVar,liftZero]
theorem sMap (σ : Nat → Expr) (a b p : Expr) :
    subst σ (transportMap a b p) = transportMap (subst σ a) (subst σ b) (subst σ p) := by
  simp only [transportMap,s_lam,sEl,comm01,subtr,sU,subVar,liftZero]

theorem contextOf (i : M Γ a univ) : T (valid Γ) := validity (choice i.1)
theorem univY (i : M Γ a univ) : Y Γ univ := reluniv (contextOf i)
theorem decoded (i : M Γ a univ) : Y Γ (el a) := relel (contextOf i) i
theorem arrow (d : Y Γ A) (e : Y Γ B) : Y Γ (arr A B) := relpi (ok d) d (wk d.1 e)
theorem famY (d : Y Γ A) (e : Y Γ B) : Y (arr A B :: Γ) (eqFam A B) :=
  same (realize (extendValid (ok d) (arrow d e).1) (eqFamS (stable d.1) (stable e.1)))
theorem codesY (i : M Γ a univ) (j : M Γ b univ) : Y Γ (equivCodes a b) :=
  same (realize (contextOf i) (codeS (stable i.1) (stable j.1)))
theorem imageBeta (i : M Γ a univ) (j : M Γ b univ) (s : M Γ p (codePath a b)) :
    Tm Γ (image a b p) (byPath a b p) (equivCodes a b) := by
  have d := idT (univY i) i j
  have h := Base.beta d (codesY i j)
    (same (realize (extendValid (ok d) d.1) (bodyS (stable i.1) (stable j.1)))) s
  simp only [inst,sBy,dropOne,subVar,env0] at h
  exact h
theorem imageRefl (i : M Γ a univ) :
    Tm Γ (image a a (refl univ a)) (oneEquiv (el a)) (equivCodes a a) := by
  have d := univY i
  have w := extendValid (extendValid (ok d) d.1) (slot d i).1
  have h := Jbeta d i (same (realize w (motiveS (stable i.1)))) (u := oneEquiv (el a))
    (by rw [codeInst]; exact same (realize (ok d) (oneEquivS (stable (decoded i).1))))
  rw [codeInst] at h
  exact chain (imageBeta i i (rf d i)) h

theorem projected (i : M Γ a univ) (j : M Γ b univ) (h : Tm Γ x y (equivCodes a b)) :
    Tm Γ (underlying a b x) (underlying a b y) (arr (el a) (el b)) :=
  relfst (contextOf i) (arrow (decoded i) (decoded j)) (famY (decoded i) (decoded j)) h
theorem projectedRefl (i : M Γ a univ) :
    Tm Γ (underlying a a (image a a (refl univ a))) (oneMap (el a)) (arr (el a) (el a)) := by
  have d := decoded i
  have l := stable d.1
  exact chain (projected i i (imageRefl i))
    (D03_01.first (arrow d d) (famY d d) (same (realize (ok d) (oneS l)))
      (u := oneProof (el a)) (by rw [instFam]; exact same (realize (ok d) (proofS l))))

theorem trMapT (i : M Γ a univ) (j : M Γ b univ) (s : M Γ p (codePath a b)) :
    M Γ (transportMap a b p) (arr (el a) (el b)) := by
  have d := decoded i
  have u := wk d.1 (univY i)
  have h := trRel u (relel (ok (wk u.1 u)) (vz u.1)) (wkM d.1 i)
    (u := var 0) (V := var 0) (vz d.1) (wkM d.1 j) (wkM d.1 s)
  exact rellam (ok d) d (wk d.1 (decoded j)) h
theorem trMapRefl (i : M Γ a univ) :
    Tm Γ (transportMap a a (refl univ a)) (oneMap (el a)) (arr (el a) (el a)) := by
  have d := decoded i
  have u := wk d.1 (univY i)
  have h := trBeta u (relel (ok (wk u.1 u)) (vz u.1)) (wkM d.1 i) (u := var 0) (vz d.1)
  exact rellam (ok d) d (wk d.1 d) h

def agreement (a b p : Expr) :=
  ident (arr (el a) (el b)) (underlying a b (image a b p)) (transportMap a b p)
theorem agreementT (i : M Γ a univ) (j : M Γ b univ) (s : M Γ p (codePath a b)) :
    Y Γ (agreement a b p) :=
  idT (arrow (decoded i) (decoded j)) (same (projected i j (imageBeta i j s)).1) (trMapT i j s)
theorem instAgreement (a b p : Expr) :
    inst (agreement (up 2 a) (var 1) (var 0)) [p,b] = agreement a b p := by
  simp only [agreement,inst,subId,sArr,sEl,underlying,s_fst,sFam,sImage,sMap,sub2,subVar,env0,env1]
theorem agrees (i : M Γ a univ) (j : M Γ b univ) (s : M Γ p (codePath a b)) :
    Holds Γ (agreement a b p) := by
  have d := univY i
  have D := agreementT (liftM d i i) (endpoint d i) (edge d i)
  have h := Jholds d i j s D (by
    rw [instAgreement]
    exact path (arrow (decoded i) (decoded i)) (chain (projectedRefl i) (symM (trMapRefl i))))
  rwa [instAgreement] at h

theorem codes : Expected.codes := by
  intro Γ a b i j
  exact ⟨realize (contextOf (same i)) (idS (stable i) (stable j)),(imageRefl (same i)).2.2,
    fun s => ⟨(imageBeta (same i) (same j) (same s)).2.2, agrees (same i) (same j) (same s)⟩⟩

/- Path induction into the product of pointwise identities. -/
theorem sValue (σ : Nat → Expr) (A B f : Expr) :
    subst (liftSub σ) (value A B f) = value (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [value,subapp,comm01,comm11,subVar,liftZero]
theorem sPoint (σ : Nat → Expr) (A B f g : Expr) :
    subst σ (pointwise A B f g) =
      pointwise (subst σ A) (subst (liftSub σ) B) (subst σ f) (subst σ g) := by
  simp only [pointwise,spi,subId,sValue]
theorem wPoint (A B f g : Expr) :
    up 1 (pointwise A B f g) = pointwise (up 1 A) (under 1 1 B) (up 1 f) (up 1 g) := by
  simpa only [shiftB,shiftVar] using sPoint (fun i => var (i+1)) A B f g
theorem sPointRefl (σ : Nat → Expr) (A B f : Expr) :
    subst σ (pointRefl A B f) = pointRefl (subst σ A) (subst (liftSub σ) B) (subst σ f) := by
  simp only [pointRefl,s_lam,subId,sValue,subrefl]
theorem sEvaluate (σ : Nat → Expr) (A B f g p : Expr) :
    subst σ (evaluatePath A B f g p) =
      evaluatePath (subst σ A) (subst (liftSub σ) B) (subst σ f) (subst σ g) (subst σ p) := by
  simp only [evaluatePath,s_based,spi,sPoint,sPointRefl,comm02,comm12,subVar]
  rfl
theorem instPoint (A B f g p : Expr) :
    inst (pointwise (up 2 A) (under 1 2 B) (up 2 f) (var 1)) [p,g] = pointwise A B f g := by
  simp only [inst,sPoint,sub2,subB,subVar,env1]

section
variable (d : Y Γ A) (e : Y (A :: Γ) B) (i : M Γ f (pi A B))
include d e i

theorem valueT : M (A :: Γ) (value A B f) B := by
  have h := wkM d.1 i
  rw [upPi] at h
  exact ret (relapp (ok e) (wk d.1 d) (wkB d.1 e) h (vz d.1)) (etaTy B)

theorem pointT (j : M Γ g (pi A B)) : Y Γ (pointwise A B f g) :=
  relpi (ok d) d (idT e (valueT d e i) (valueT d e j))

theorem pointReflT : M Γ (pointRefl A B f) (pointwise A B f f) :=
  rellam (ok d) d (idT e (valueT d e i) (valueT d e i)) (rf e (valueT d e i))

theorem pointMotive : Y (JCtx Γ (pi A B) f)
    (pointwise (up 2 A) (under 1 2 B) (up 2 f) (var 1)) := by
  have h := relpi (ok d) d e
  exact pointT (liftY h i d) (liftB h i e) (ret (liftM h i i) (upPi ..))
    (ret (endpoint h i) (upPi ..))

theorem evaluateT (j : M Γ g (pi A B)) (s : M Γ p (ident (pi A B) f g)) :
    M Γ (evaluatePath A B f g p) (pointwise A B f g) := by
  have h := Jrel (relpi (ok d) d e) i (pointMotive d e i)
    (ret (pointReflT d e i) (instPoint A B f f (refl (pi A B) f)).symm) j s
  exact ret h (instPoint ..)

theorem evaluateRefl :
    Tm Γ (evaluatePath A B f f (refl (pi A B) f)) (pointRefl A B f) (pointwise A B f f) := by
  have h := Jbeta (relpi (ok d) d e) i (pointMotive d e i)
    (ret (pointReflT d e i) (instPoint A B f f (refl (pi A B) f)).symm)
  exact ret h (instPoint ..)

theorem happlyBody (j : M Γ g (pi A B)) :
    M (ident (pi A B) f g :: Γ)
      (evaluatePath (up 1 A) (under 1 1 B) (up 1 f) (up 1 g) (var 0))
      (up 1 (pointwise A B f g)) := by
  have h := idT (relpi (ok d) d e) i j
  have s := vz h.1
  rw [upId,upPi] at s
  rw [wPoint]
  exact evaluateT (wk h.1 d) (wkB h.1 e) (ret (wkM h.1 i) (upPi ..))
    (ret (wkM h.1 j) (upPi ..)) s

theorem happlyT (j : M Γ g (pi A B)) :
    M Γ (happly A B f g) (arr (ident (pi A B) f g) (pointwise A B f g)) := by
  have h := idT (relpi (ok d) d e) i j
  exact rellam (ok d) h (wk h.1 (pointT d e i j)) (happlyBody d e i j)

theorem happlyBeta (j : M Γ g (pi A B)) (s : M Γ p (ident (pi A B) f g)) :
    Tm Γ (ev (ident (pi A B) f g) (pointwise A B f g) (happly A B f g) p)
      (evaluatePath A B f g p) (pointwise A B f g) := by
  have h := Base.beta (idT (relpi (ok d) d e) i j) (pointT d e i j) (happlyBody d e i j) s
  simp only [inst,sEvaluate,dropOne,dropB,subVar,env0] at h
  exact h
end

theorem sections : Expected.sections := by
  intro Γ A B f g d e i j
  have D := same d
  have F := same e
  have I := same i
  exact ⟨(happlyT D F I (same j)).1,
    (chain (happlyBeta D F I I (rf (relpi (ok D) D F) I)) (evaluateRefl D F I)).2.2,
    fun s => (happlyBeta D F I (same j) (same s)).2.2⟩

end PC2D1.FND04.TheoryT.IdToEquiv
