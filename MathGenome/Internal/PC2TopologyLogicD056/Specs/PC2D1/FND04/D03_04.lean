import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Hedberg

namespace PC2D1.FND04.TheoryT.Truncation
open Expr Syntax Judgment PathOps Hedberg

def pathsFrom (A x : Expr) :=
  pi A (ident (up 1 A) (up 1 x) (var 0))

def contractible (A : Expr) :=
  sigma A (pathsFrom (up 1 A) (var 0))

def onPaths (F : Expr → Expr) (A : Expr) :=
  pi A (pi (up 1 A) (F (ident (up 1 (up 1 A)) (var 1) (var 0))))

/-- Index n denotes truncation level n − 2. -/
def level : Nat → Expr → Expr
  | 0 => contractible
  | n+1 => onPaths (level n)

def Converts (F G : Expr → Expr) : Prop :=
  ∀ {Γ A t}, T (ty Γ A) → T (tm Γ t (F A)) → Holds Γ (G A)

def propositions : Prop :=
  Converts propType (level 1) ∧ Converts (level 1) propType

def sets : Prop :=
  Converts setType (level 2) ∧ Converts (level 2) setType

def monotone : Prop := ∀ n, Converts (level n) (level (n+1))

def decidableSets : Prop := Hedberg.statement

end PC2D1.FND04.TheoryT.Truncation
