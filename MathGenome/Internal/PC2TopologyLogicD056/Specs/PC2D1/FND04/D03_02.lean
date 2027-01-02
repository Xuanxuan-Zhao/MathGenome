import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_01

namespace PC2D1.FND04.TheoryT.D03_02
open Expr Syntax Judgment PathOps D03_01

def paths (A x : Expr) := ident (up 1 A) (up 1 x) (var 0)
def ends (A x : Expr) := ident (up 1 A) (var 0) (up 1 x)
def cone (A x : Expr) := pi A (paths A x)
def contractions (A : Expr) := cone (up 1 A) (var 0)
def isContr (A : Expr) := sigma A (contractions A)
def fiberTy (A B f b : Expr) := sigma A (fib A B f b)
def over (A B f : Expr) := isContr (fiberTy (up 1 A) (up 1 B) (up 1 f) (var 0))
def isEquiv (A B f : Expr) := pi B (over A B f)
def equivTy (A B : Expr) := sigma (arr A B) (isEquiv (up 1 A) (up 1 B) (var 0))

def loopMap (A B f g a : Expr) := ev B A g (ev A B f a)
def rt (A B f g : Expr) :=
  ident (up 1 A) (loopMap (up 1 A) (up 1 B) (up 1 f) (up 1 g) (var 0)) (var 0)
def atPt (A B f g h a : Expr) := app A (rt A B f g) h a

def corrected (A B f g h k b : Expr) :=
  let x := ev B A g b
  let y := loopMap B A g f b
  let z := loopMap B A g f y
  cat B y y b (cat B y z y (inv B z y (atPt B A g f k y))
    (ap A B f (loopMap A B f g x) x (atPt A B f g h x))) (atPt B A g f k b)

def formation : Prop := ∀ {Γ A B}, T (ty Γ A) → T (ty Γ B) →
  T (ty Γ (isContr A)) ∧ T (ty Γ (equivTy A B)) ∧
  ∀ {f}, T (tm Γ f (arr A B)) → T (ty Γ (isEquiv A B f)) ∧
    ∀ {b}, T (tm Γ b B) → T (ty Γ (fiberTy A B f b))

def toInverse : Prop := ∀ {Γ A B f}, T (ty Γ A) → T (ty Γ B) →
  T (tm Γ f (arr A B)) → Holds Γ (isEquiv A B f) →
  ∃ g, T (tm Γ g (arr B A)) ∧ Holds Γ (roundTrip A B f g) ∧ Holds Γ (roundTrip B A g f)

def compatibility : Prop := ∀ {Γ A B f g h k a}, T (ty Γ A) → T (ty Γ B) →
  T (tm Γ f (arr A B)) → T (tm Γ g (arr B A)) →
  T (tm Γ h (roundTrip A B f g)) → T (tm Γ k (roundTrip B A g f)) →
  T (tm Γ a A) →
  Holds Γ (ident (ident B (loopMap B A g f (ev A B f a)) (ev A B f a))
    (corrected A B f g h k (ev A B f a))
    (ap A B f (loopMap A B f g a) a (atPt A B f g h a)))

def fromInverse : Prop := ∀ {Γ A B f g}, T (ty Γ A) → T (ty Γ B) →
  T (tm Γ f (arr A B)) → T (tm Γ g (arr B A)) →
  Holds Γ (roundTrip A B f g) → Holds Γ (roundTrip B A g f) → Holds Γ (isEquiv A B f)

def retract : Prop := ∀ {Γ A B f g}, T (ty Γ A) → T (ty Γ B) →
  T (tm Γ f (arr A B)) → T (tm Γ g (arr B A)) →
  Holds Γ (roundTrip A B f g) → Holds Γ (isContr B) → Holds Γ (isContr A)

def singletons : Prop := ∀ {Γ A x}, T (ty Γ A) → T (tm Γ x A) →
  Holds Γ (cone (sigma A (paths A x)) (pair A (paths A x) x (refl A x))) ∧
  Holds Γ (cone (sigma A (ends A x)) (pair A (ends A x) x (refl A x))) ∧
  Holds Γ (isContr (sigma A (paths A x))) ∧ Holds Γ (isContr (sigma A (ends A x)))
end PC2D1.FND04.TheoryT.D03_02
