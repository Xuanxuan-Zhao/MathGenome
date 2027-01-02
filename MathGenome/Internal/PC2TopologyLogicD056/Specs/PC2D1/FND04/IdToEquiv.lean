import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_02

namespace PC2D1.FND04.TheoryT.IdToEquiv
open Expr Syntax Judgment PathOps D03_02

def fragment : Rules where
  formation
    | .pi | .sigma | .lam | .app | .pair | .fst | .snd | .ident | .refl | .based
    | .univ | .el | .cPi | .cSigma | .cId => True
    | _ => False
  computation
    | .beta | .eta | .first | .second | .pairEta | .basedRefl | .cPi | .cSigma | .cId => True
    | _ => False
  extension := fun _ _ => False

def oneMap (A : Expr) := lam A (up 1 A) (var 0)
def singletonTy (A y : Expr) := sigma A (fib A A (oneMap A) y)
def center (A y : Expr) := pair A (fib A A (oneMap A) y) y (refl A y)
def toPair (A x y p : Expr) :=
  ident (singletonTy A y) (center A y) (pair A (fib A A (oneMap A) y) x p)
def joinEnd (A x y p : Expr) :=
  based A x (toPair (up 2 A) (up 2 x) (var 1) (var 0))
    (refl (singletonTy A x) (center A x)) y p
def joinArbitrary (A y z : Expr) :=
  joinEnd A (fst A (fib A A (oneMap A) y) z) y (snd A (fib A A (oneMap A) y) z)
def contractEnd (A y : Expr) :=
  let S := singletonTy A y
  let c := center A y
  pair S (contractions S) c
    (lam S (paths S c) (joinArbitrary (up 1 A) (up 1 y) (var 0)))
def oneProof (A : Expr) :=
  lam A (over A A (oneMap A)) (contractEnd (up 1 A) (var 0))
def eqFam (A B : Expr) := isEquiv (up 1 A) (up 1 B) (var 0)
def oneEquiv (A : Expr) := pair (arr A A) (eqFam A A) (oneMap A) (oneProof A)

def equivCodes (a b : Expr) := equivTy (el a) (el b)
def codePath (a b : Expr) := ident univ a b
def byPath (a b p : Expr) :=
  based univ a (equivCodes (up 2 a) (var 1)) (oneEquiv (el a)) b p
def idtoeqv (a b : Expr) :=
  lam (codePath a b) (up 1 (equivCodes a b)) (byPath (up 1 a) (up 1 b) (var 0))
def image (a b p : Expr) := ev (codePath a b) (equivCodes a b) (idtoeqv a b) p
def underlying (a b e : Expr) := fst (arr (el a) (el b)) (eqFam (el a) (el b)) e
def transportMap (a b p : Expr) :=
  lam (el a) (up 1 (el b))
    (tr univ (el (var 0)) (up 1 a) (up 1 b) (up 1 p) (var 0))
def univalence := pi univ (pi univ
  (isEquiv (codePath (var 1) (var 0)) (equivCodes (var 1) (var 0)) (idtoeqv (var 1) (var 0))))

def value (A B f : Expr) := app (up 1 A) (under 1 1 B) (up 1 f) (var 0)
def pointwise (A B f g : Expr) := pi A (ident B (value A B f) (value A B g))
def pointRefl (A B f : Expr) :=
  lam A (ident B (value A B f) (value A B f)) (refl B (value A B f))
def evaluatePath (A B f g p : Expr) :=
  based (pi A B) f (pointwise (up 2 A) (under 1 2 B) (up 2 f) (var 1))
    (pointRefl A B f) g p
def happly (A B f g : Expr) :=
  lam (ident (pi A B) f g) (up 1 (pointwise A B f g))
    (evaluatePath (up 1 A) (under 1 1 B) (up 1 f) (up 1 g) (var 0))

namespace Expected
def formation : Prop := Provable fragment (ty [] univalence) ∧
  ∀ {Γ}, T (valid Γ) → T (ty Γ univalence)
def codes : Prop := ∀ {Γ a b}, T (tm Γ a univ) → T (tm Γ b univ) →
  T (tm Γ (idtoeqv a b) (arr (codePath a b) (equivCodes a b))) ∧
  T (tmEq Γ (image a a (refl univ a)) (oneEquiv (el a)) (equivCodes a a)) ∧
  ∀ {p}, T (tm Γ p (codePath a b)) →
    T (tmEq Γ (image a b p) (byPath a b p) (equivCodes a b)) ∧
    Holds Γ (ident (arr (el a) (el b)) (underlying a b (image a b p)) (transportMap a b p))
def sections : Prop := ∀ {Γ A B f g}, T (ty Γ A) → T (ty (A :: Γ) B) →
  T (tm Γ f (pi A B)) → T (tm Γ g (pi A B)) →
  T (tm Γ (happly A B f g) (arr (ident (pi A B) f g) (pointwise A B f g))) ∧
  T (tmEq Γ (ev (ident (pi A B) f f) (pointwise A B f f) (happly A B f f) (refl (pi A B) f))
    (pointRefl A B f) (pointwise A B f f)) ∧
  ∀ {p}, T (tm Γ p (ident (pi A B) f g)) →
    T (tmEq Γ (ev (ident (pi A B) f g) (pointwise A B f g) (happly A B f g) p)
      (evaluatePath A B f g p) (pointwise A B f g))
end Expected
end PC2D1.FND04.TheoryT.IdToEquiv
