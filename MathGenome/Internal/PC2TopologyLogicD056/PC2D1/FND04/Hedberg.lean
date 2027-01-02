import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Hedberg
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D03_01

namespace PC2D1.FND04.TheoryT.Hedberg
open Expr Syntax Judgment PathOps LiftT C04_01 C04_02
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {Γ : Ctx} {P A x y p q s d : Expr}

theorem negT (h : Y Γ P) : Y Γ (arr P void) :=
  relpi (ok h) h (relvoid (ok (wk h.1 h)))

theorem decisionT (h : Y Γ P) : Y Γ (decision P) :=
  relplus (ok h) h (negT h)

theorem subDecision (σ : Nat → Expr) (P : Expr) :
    subst σ (decision P) = decision (subst σ P) := rfl

-- In the impossible branch we can simply retain the argument.
def pick (P s p : Expr) := cases P (arr P void) (up 1 P) (var 0) (up 1 p) s

theorem subPick (σ : Nat → Expr) (P s p : Expr) :
    subst σ (pick P s p) = pick (subst σ P) (subst σ s) (subst σ p) := by
  simp only [pick, cases, subst, comm01]
  rfl

theorem fresh (a P : Expr) : atNew 1 (up 1 P) a = up 1 P := by
  rw [atNew, envUp, envNil]

theorem pickT (h : Y Γ P) (i : M Γ s (decision P)) (a : M Γ p P) :
    M Γ (pick P s p) P := by
  have t := relcases (ok h) h (negT h) (wk (decisionT h).1 h)
    (by rw [fresh]; exact vz h.1 : M _ (var 0) _)
    (by rw [fresh]; exact wkM (negT h).1 a : M _ (up 1 p) _) i
  rw [dropUp] at t
  exact t

theorem pickLeft (h : Y Γ P) (i : M Γ x P) (a : M Γ p P) :
    Tm Γ (pick P (left P (arr P void) x) p) x P := by
  have t := computation (.left P (arr P void) (up 1 P) (var 0) (up 1 p) x) (ok h)
    (Fin.cases h.1 (Fin.cases (negT h).1 (Fin.cases (wk (decisionT h).1 h).1
      (Fin.cases (by simpa only [fresh] using! (vz h.1).1)
      (Fin.cases (by simpa only [fresh] using! (wkM (negT h).1 a).1)
      (Fin.cases i.1 (fun j => Fin.elim0 j)))))))
  rw [dropUp] at t
  exact t

def agree (P s p q : Expr) := ident P (pick P s p) (pick P s q)
theorem subAgree (σ : Nat → Expr) (P s p q : Expr) :
    subst σ (agree P s p q) =
    agree (subst σ P) (subst σ s) (subst σ p) (subst σ q) := by
  simp only [agree,subId,subPick]

theorem agreeT (h : Y Γ P) (i : M Γ s (decision P)) (a : M Γ p P) (b : M Γ q P) :
    Y Γ (agree P s p q) := idT h (pickT h i a) (pickT h i b)

theorem impossible (h : Y Γ P) (a : M Γ p void) : Holds Γ P := by
  have t := relabort (ok h) (wk (relvoid (ok h)).1 h) a
  rw [dropUp] at t
  exact ⟨_,t.1⟩

theorem constantPick (h : Y Γ P) (i : M Γ s (decision P)) (a : M Γ p P) (b : M Γ q P) :
    Holds Γ (agree P s p q) := by
  have n := negT h
  have w := (decisionT h).1
  have m := agreeT (wk w h) (vz w) (wkM w a) (wkM w b)
  have l := path (wk h.1 h) (chain (pickLeft (wk h.1 h) (vz h.1) (wkM h.1 a))
    (symM (pickLeft (wk h.1 h) (vz h.1) (wkM h.1 b))))
  have r := impossible (agreeT (wk n.1 h)
    (relright (ok (wk n.1 h)) (wk n.1 h) (negT (wk n.1 h)) (vz n.1))
    (wkM n.1 a) (wkM n.1 b))
    (evalT (wk n.1 h) (relvoid (ok (wk n.1 h))) (vz n.1) (wkM n.1 a))
  obtain ⟨u,hu⟩ := l
  obtain ⟨v,hv⟩ := r
  have t := relcases (l := u) (l' := u) (r := v) (r' := v) (ok h) h n m
    (by simp only [atNew,subAgree,envUp,shiftVar,subVar,env]; exact same hu)
    (by simp only [atNew,subAgree,envUp,shiftVar,subVar,env]; exact same hv) i
  simp only [inst,subAgree,envUp,envNil,upZero,subVar,env0] at t
  exact ⟨_,t.1⟩

def family (A x : Expr) := decision (ident (up 1 A) (up 1 x) (var 0))
theorem subFamily (σ : Nat → Expr) (A x : Expr) :
    subst (liftSub σ) (family A x) = family (subst σ A) (subst σ x) := by
  simp only [family,subDecision,subId,comm01,subVar,liftZero]

theorem subFrom (σ : Nat → Expr) (A x : Expr) :
    subst σ (decisionsFrom A x) = decisionsFrom (subst σ A) (subst σ x) := by
  change pi _ (subst (liftSub σ) (family A x)) = _
  rw [subFamily]
  rfl

theorem upFrom (A x : Expr) :
    up 1 (decisionsFrom A x) = decisionsFrom (up 1 A) (up 1 x) := by
  simpa only [shiftVar] using subFrom (fun i => var (i+1)) A x

def select (A x d y p : Expr) :=
  pick (ident A x y) (app A (family A x) d y) p

theorem selectT (h : Y Γ A) (i : M Γ x A) (f : M Γ d (decisionsFrom A x))
    (j : M Γ y A) (a : M Γ p (ident A x y)) :
    M Γ (select A x d y p) (ident A x y) := by
  have t := relapp (ok h) h (decisionT (slot h i)) f j
  simp only [inst,subDecision,subId,envUp,envNil,upZero,subVar,env0] at t
  exact pickT (idT h i j) t a

theorem subSelect (σ : Nat → Expr) (A x d y p : Expr) :
    subst σ (select A x d y p) =
    select (subst σ A) (subst σ x) (subst σ d) (subst σ y) (subst σ p) := by
  simp only [select,subPick,subId,subapp,subFamily]

theorem normalized (h : Y Γ A) (i : M Γ x A) (f : M Γ d (decisionsFrom A x))
    (j : M Γ y A) (a : M Γ p (ident A x y)) :
    Holds Γ (ident (ident A x y)
      (cat A x x y (inv A x x (select A x d x (refl A x))) (select A x d y p)) p) := by
  have loop := selectT h i f i (rf h i)
  have k := invRel h i i loop
  have hf := liftM h i f
  rw [upMore 1 (decisionsFrom A x),upFrom,upFrom,← upMore 1,← upMore 1] at hf
  have H := liftY h i h
  have I := liftM h i i
  have J := endpoint h i
  have E := edge h i
  have K := liftM h i k
  rw [upId] at K
  have m := idT (idT H I J) (catRel H I I K J (selectT H I hf J E)) E
  have t := Jholds h i j a m (by
    simp only [inst,subId,subcat,subSelect,sub2,subVar,env0,env1]
    exact leftInv h.1 i.1 i.1 loop.1)
  simp only [inst,subId,subcat,subSelect,sub2,subVar,env0,env1] at t
  exact t

theorem parallel (h : Y Γ A) (i : M Γ x A) (f : M Γ d (decisionsFrom A x))
    (j : M Γ y A) (a : M Γ p (ident A x y)) (b : M Γ q (ident A x y)) :
    Holds Γ (ident (ident A x y) p q) := by
  have t := relapp (ok h) h (decisionT (slot h i)) f j
  simp only [inst,subDecision,subId,envUp,envNil,upZero,subVar,env0] at t
  have k := invRel h i i (selectT h i f i (rf h i))
  have u := selectT h i f j a
  have v := selectT h i f j b
  exact sandwich (idT h i j) a b (catRel h i i k j u) (catRel h i i k j v)
    (normalized h i f j a) (normalized h i f j b)
    (mapSecond h i i j k u v (constantPick (idT h i j) t a b))

theorem abstractPi (h : Y Γ A) (b : Y (A :: Γ) P ∧ Holds (A :: Γ) P) :
    Y Γ (pi A P) ∧ Holds Γ (pi A P) := by
  obtain ⟨m,u,t⟩ := b
  exact ⟨relpi (ok h) h m,_,(rellam (ok h) h m (same t)).1⟩

theorem fromAt (h : Y Γ A) (i : M Γ x A) (f : M Γ d (decEqType A)) :
    M Γ (app A (decisionsFrom (up 1 A) (var 0)) d x) (decisionsFrom A x) := by
  have H := wk h.1 h
  have m := relpi (ok H) H (decisionT (slot H (vz h.1)))
  have t := relapp (B := decisionsFrom (up 1 A) (var 0))
    (B' := decisionsFrom (up 1 A) (var 0)) (ok h) h m f i
  simp only [inst,subFrom,envUp,envNil,upZero,subVar,env0] at t
  exact t

theorem upDec (A : Expr) : up 1 (decEqType A) = decEqType (up 1 A) := by
  rw [← shiftVar]
  change pi _ (subst (liftSub _) (decisionsFrom (up 1 A) (var 0))) = _
  rw [subFrom,comm01,shiftVar]
  rfl

theorem propPaths (h : Y Γ A) (i : M Γ x A) (f : M Γ d (decisionsFrom A x))
    (j : M Γ y A) :
    Y Γ (propType (ident A x y)) ∧ Holds Γ (propType (ident A x y)) := by
  have P := idT h i j
  have Q := wk P.1 P
  have a := wkM Q.1 (vz P.1)
  have b := vz Q.1
  have g := wkM Q.1 (wkM P.1 f)
  simp only [upFrom] at g
  refine abstractPi P (abstractPi Q ⟨idT (wk Q.1 Q) a b, ?_⟩)
  exact parallel (wk Q.1 (wk P.1 h)) (wkM Q.1 (wkM P.1 i)) g
    (wkM Q.1 (wkM P.1 j)) a b

theorem hedberg : statement := by
  intro Γ A d h f
  have H : Y Γ A := same h
  have I := wk h H
  have g := wkM h (same f : M Γ d (decEqType A))
  rw [upDec] at g
  have k := wkM I.1 (fromAt I (vz h) g)
  rw [upFrom] at k
  exact (abstractPi H (abstractPi I (propPaths (wk I.1 I)
    (wkM I.1 (vz h)) k (vz I.1)))).2

end PC2D1.FND04.TheoryT.Hedberg
