import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C04_02

namespace PC2D1.FND04.TheoryT.PathOps
open Expr Syntax Judgment

def ev (A D f x : Expr) := app A (up 1 D) f x
def inv (A x y p : Expr) :=
  based A x (ident (up 2 A) (var 1) (up 2 x)) (refl A x) y p
def cat (A x y z p q : Expr) :=
  based A y (ident (up 2 A) (up 2 x) (var 1)) p z q
def tr (A B x y p u : Expr) := based A x (up 1 B) u y p
def ap (A D f x y p : Expr) :=
  based A x (ident (up 2 D) (up 2 (ev A D f x))
    (ev (up 2 A) (up 2 D) (up 2 f) (var 1))) (refl D (ev A D f x)) y p
def comp (A D E f g : Expr) :=
  lam A (up 1 E) (ev (up 1 D) (up 1 E) (up 1 g)
    (ev (up 1 A) (up 1 D) (up 1 f) (var 0)))
def fib (A D f b : Expr) :=
  ident (up 1 D) (ev (up 1 A) (up 1 D) (up 1 f) (var 0)) (up 1 b)
def hom (A D f g : Expr) :=
  ident (up 1 D) (ev (up 1 A) (up 1 D) (up 1 f) (var 0))
    (ev (up 1 A) (up 1 D) (up 1 g) (var 0))
def apdMotive (A B j x : Expr) :=
  ident (inst (under 1 2 B) [var 1])
    (tr (up 2 A) (under 1 2 B) (up 2 x) (var 1) (var 0)
      (app (up 2 A) (under 1 2 B) (up 2 j) (up 2 x)))
    (app (up 2 A) (under 1 2 B) (up 2 j) (var 1))
def apd (A B j x y p : Expr) :=
  based A x (apdMotive A B j x) (refl (inst B [x]) (app A B j x)) y p

def Holds (Γ : Ctx) (P : Expr) := ∃ t, T (tm Γ t P)

namespace Expected
def weakenRules : Prop := ∀ {R : Rules}, (∀ h, R.formation h) →
  (∀ h, R.computation h) → ∀ {j}, T j → Provable R j
def inverse : Prop := ∀ {Γ A x y p},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ (inv A x y p) (ident A y x))
def compose : Prop := ∀ {Γ A x y z p q},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ z (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ q (ident A y z)) →
  T (tm Γ (cat A x y z p q) (ident A x z))
def transport : Prop := ∀ {Γ A B x y p u},
  T (ty Γ A) →
  T (ty (A :: Γ) B) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ u (inst B [x])) →
  T (tm Γ (tr A B x y p u) (inst B [y]))
def action : Prop := ∀ {Γ A D f x y p},
  T (ty Γ A) →
  T (ty Γ D) →
  T (tm Γ f (arr A D)) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ (ap A D f x y p) (ident D (ev A D f x) (ev A D f y)))
def invRefl : Prop := ∀ {Γ A x},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tmEq Γ (inv A x x (refl A x)) (refl A x) (ident A x x))
def catRefl : Prop := ∀ {Γ A x y p},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  T (tmEq Γ (cat A x y y p (refl A y)) p (ident A x y))
def trRefl : Prop := ∀ {Γ A B x u},
  T (ty Γ A) →
  T (ty (A :: Γ) B) →
  T (tm Γ x (A)) →
  T (tm Γ u (inst B [x])) →
  T (tmEq Γ (tr A B x x (refl A x) u) u (inst B [x]))
def apRefl : Prop := ∀ {Γ A D f x},
  T (ty Γ A) →
  T (ty Γ D) →
  T (tm Γ f (arr A D)) →
  T (tm Γ x (A)) →
  T (tmEq Γ (ap A D f x x (refl A x)) (refl D (ev A D f x)) (ident D (ev A D f x) (ev A D f x)))
def leftUnit : Prop := ∀ {Γ A x y p},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (ident A x y) (cat A x x y (refl A x) p) p)
def rightUnit : Prop := ∀ {Γ A x y p},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (ident A x y) (cat A x y y p (refl A y)) p)
def leftInv : Prop := ∀ {Γ A x y p},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (ident A y y) (cat A y x y (inv A x y p) p) (refl A y))
def rightInv : Prop := ∀ {Γ A x y p},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (ident A x x) (cat A x y x p (inv A x y p)) (refl A x))
def assoc : Prop := ∀ {Γ A x y z w p q r},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ z (A)) →
  T (tm Γ w (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ q (ident A y z)) →
  T (tm Γ r (ident A z w)) →
  Holds Γ (ident (ident A x w) (cat A x z w (cat A x y z p q) r)
    (cat A x y w p (cat A y z w q r)))
def trCat : Prop := ∀ {Γ A B x y z p q u},
  T (ty Γ A) →
  T (ty (A :: Γ) B) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ z (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ q (ident A y z)) →
  T (tm Γ u (inst B [x])) →
  Holds Γ (ident (inst B [z]) (tr A B x z (cat A x y z p q) u) (tr A B y z q (tr A B x y p u)))
def trInv : Prop := ∀ {Γ A B x y p u},
  T (ty Γ A) →
  T (ty (A :: Γ) B) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ u (inst B [x])) →
  Holds Γ (ident (inst B [x]) (tr A B y x (inv A x y p) (tr A B x y p u)) u)
def invTr : Prop := ∀ {Γ A B x y p t},
  T (ty Γ A) →
  T (ty (A :: Γ) B) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ t (inst B [y])) →
  Holds Γ (ident (inst B [y]) (tr A B x y p (tr A B y x (inv A x y p) t)) t)
def apCat : Prop := ∀ {Γ A D f x y z p q},
  T (ty Γ A) →
  T (ty Γ D) →
  T (tm Γ f (arr A D)) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ z (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ q (ident A y z)) →
  Holds Γ (ident (ident D (ev A D f x) (ev A D f z)) (ap A D f x z (cat A x y z p q))
    (cat D (ev A D f x) (ev A D f y) (ev A D f z) (ap A D f x y p) (ap A D f y z q)))
def apInv : Prop := ∀ {Γ A D f x y p},
  T (ty Γ A) →
  T (ty Γ D) →
  T (tm Γ f (arr A D)) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (ident D (ev A D f y) (ev A D f x)) (ap A D f y x (inv A x y p))
    (inv D (ev A D f x) (ev A D f y) (ap A D f x y p)))
def apComp : Prop := ∀ {Γ A D E f k x y p},
  T (ty Γ A) →
  T (ty Γ D) →
  T (ty Γ E) →
  T (tm Γ f (arr A D)) →
  T (tm Γ k (arr D E)) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (ident E (ev D E k (ev A D f x)) (ev D E k (ev A D f y)))
    (ap A E (comp A D E f k) x y p) (ap D E k (ev A D f x) (ev A D f y) (ap A D f x y p)))
def dependent : Prop := ∀ {Γ A B j x y p},
  T (ty Γ A) →
  T (ty (A :: Γ) B) →
  T (tm Γ j (pi A B)) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (inst B [y]) (tr A B x y p (app A B j x)) (app A B j y))
def apdTyping : Prop := ∀ {Γ A B j x y p},
  T (ty Γ A) → T (ty (A :: Γ) B) → T (tm Γ j (pi A B)) →
  T (tm Γ x A) → T (tm Γ y A) → T (tm Γ p (ident A x y)) →
  T (tm Γ (apd A B j x y p)
    (ident (inst B [y]) (tr A B x y p (app A B j x)) (app A B j y)))
def apdRefl : Prop := ∀ {Γ A B j x},
  T (ty Γ A) → T (ty (A :: Γ) B) → T (tm Γ j (pi A B)) → T (tm Γ x A) →
  T (tmEq Γ (apd A B j x x (refl A x)) (refl (inst B [x]) (app A B j x))
    (ident (inst B [x]) (tr A B x x (refl A x) (app A B j x)) (app A B j x)))
def natural : Prop := ∀ {Γ A D f g H x y p},
  T (ty Γ A) →
  T (ty Γ D) →
  T (tm Γ f (arr A D)) →
  T (tm Γ g (arr A D)) →
  T (tm Γ H (pi A (hom A D f g))) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  Holds Γ (ident (ident D (ev A D f x) (ev A D g y))
    (cat D (ev A D f x) (ev A D f y) (ev A D g y) (ap A D f x y p) (app A (hom A D f g) H y))
    (cat D (ev A D f x) (ev A D g x) (ev A D g y) (app A (hom A D f g) H x) (ap A D g x y p)))
def fiberTransport : Prop := ∀ {Γ A D f b x y p a},
  T (ty Γ A) →
  T (ty Γ D) →
  T (tm Γ f (arr A D)) →
  T (tm Γ b (D)) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ a (ident D (ev A D f x) b)) →
  Holds Γ (ident (ident D (ev A D f y) b) (tr A (fib A D f b) x y p a)
    (cat D (ev A D f y) (ev A D f x) b (inv D (ev A D f x) (ev A D f y) (ap A D f x y p)) a))
def cancelLeft : Prop := ∀ {Γ A x y z p q l h},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ z (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ q (ident A y z)) →
  T (tm Γ l (ident A y z)) →
  T (tm Γ h (ident (ident A x z) (cat A x y z p q) (cat A x y z p l))) →
  Holds Γ (ident (ident A y z) q l)
def cancelRight : Prop := ∀ {Γ A x y z p q v h},
  T (ty Γ A) →
  T (tm Γ x (A)) →
  T (tm Γ y (A)) →
  T (tm Γ z (A)) →
  T (tm Γ p (ident A x y)) →
  T (tm Γ q (ident A y z)) →
  T (tm Γ v (ident A x y)) →
  T (tm Γ h (ident (ident A x z) (cat A x y z p q) (cat A x y z v q))) →
  Holds Γ (ident (ident A x y) p v)
end Expected
end PC2D1.FND04.TheoryT.PathOps
