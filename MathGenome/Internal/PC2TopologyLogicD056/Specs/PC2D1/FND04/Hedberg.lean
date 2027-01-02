import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D03_01

namespace PC2D1.FND04.TheoryT.Hedberg
open Expr Syntax Judgment PathOps

def decision (P : Expr) := plus P (arr P void)

def decisionsFrom (A x : Expr) :=
  pi A (decision (ident (up 1 A) (up 1 x) (var 0)))

def decEqType (A : Expr) := pi A (decisionsFrom (up 1 A) (var 0))

def propType (P : Expr) :=
  pi P (pi (up 1 P) (ident (up 1 (up 1 P)) (var 1) (var 0)))

def setType (A : Expr) :=
  pi A (pi (up 1 A) (propType (ident (up 1 (up 1 A)) (var 1) (var 0))))

/-- In any context of base T, a decision term yields a set witness. -/
def statement : Prop := ∀ {Γ A d}, T (ty Γ A) →
  T (tm Γ d (decEqType A)) → Holds Γ (setType A)

end PC2D1.FND04.TheoryT.Hedberg
