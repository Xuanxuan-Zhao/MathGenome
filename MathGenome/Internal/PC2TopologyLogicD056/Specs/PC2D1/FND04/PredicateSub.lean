import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionOrders
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HA

namespace PC2D1.FND04.PredicateSub
open Arithmetic HilbertSyntax InductionOrders

/-- The two predecessor conventions in natural deduction, with the
outer conclusion and domain shared. The list binds the parameters. -/
def inductionForm (paired : Bool) (params : List Nat) (x y : Nat)
    (D E R A B : HA.Form [1]) : HA.Form [1] :=
  let prev := FOL.Formula.all y (if paired then (E.conj R).imp B else E.imp (R.imp B))
  let prog := FOL.Formula.all x (D.imp (prev.imp A))
  params.foldr FOL.Formula.all (prog.imp (.all x (D.imp A)))

namespace Expected

def instances : Prop :=
  ∀ p : Presentation, Proves PAX p.test → ∀ (x : Nat) (B : Fm [1]), Proves PAX (p.TI x B)

def bridge : Prop :=
  ∀ (params : List Nat) (x y : Nat) (D E R A B : HA.Form [1]) (b : Bool),
    Deductions.Derives false ∅
      ((inductionForm b params x y D E R A B).imp
       (inductionForm (!b) params x y D E R A B))

end Expected
end PC2D1.FND04.PredicateSub
