import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PathOps

namespace PC2D1.FND04.TheoryT.D03_01
open Expr Syntax Judgment PathOps

def fiber (A B x u y t : Expr) :=
  ident (up 1 (inst B [y]))
    (tr (up 1 A) (under 1 1 B) (up 1 x) (up 1 y) (var 0) (up 1 u)) (up 1 t)

def code (A B x u y t : Expr) := sigma (ident A x y) (fiber A B x u y t)

def proj (A B : Expr) :=
  lam (sigma A B) (up 1 A) (fst (up 1 A) (under 1 1 B) (var 0))

/-- The body of the homotopy at the newest argument. -/
def roundTrip (P Q f g : Expr) :=
  pi P (ident (up 1 P)
    (ev (up 1 Q) (up 1 P) (up 1 g) (ev (up 1 P) (up 1 Q) (up 1 f) (var 0))) (var 0))

def agrees (A B x u y t f : Expr) :=
  let S := sigma A B
  let v := pair A B x u
  let w := pair A B y t
  let P := ident S v w
  pi P (ident (up 1 (ident A x y))
    (fst (up 1 (ident A x y)) (under 1 1 (fiber A B x u y t))
      (ev (up 1 P) (up 1 (code A B x u y t)) (up 1 f) (var 0)))
    (ap (up 1 S) (up 1 A) (up 1 (proj A B)) (up 1 v) (up 1 w) (var 0)))

def pairPaths : Prop := ∀ {Γ A B x u y t},
  T (ty Γ A) → T (ty (A :: Γ) B) →
  T (tm Γ x A) → T (tm Γ u (inst B [x])) →
  T (tm Γ y A) → T (tm Γ t (inst B [y])) →
  let P := ident (sigma A B) (pair A B x u) (pair A B y t)
  let Q := code A B x u y t
  ∃ f g, T (tm Γ f (arr P Q)) ∧ T (tm Γ g (arr Q P)) ∧
    Holds Γ (roundTrip P Q f g) ∧ Holds Γ (roundTrip Q P g f) ∧
    Holds Γ (agrees A B x u y t f)

open PathOps.Expected in
def laws : Prop :=
  leftUnit ∧ rightUnit ∧ leftInv ∧ rightInv ∧ assoc ∧ trCat ∧ trInv ∧ invTr ∧
  apCat ∧ apInv ∧ apComp ∧ dependent ∧ natural ∧ fiberTransport ∧ cancelLeft ∧ cancelRight
end PC2D1.FND04.TheoryT.D03_01
