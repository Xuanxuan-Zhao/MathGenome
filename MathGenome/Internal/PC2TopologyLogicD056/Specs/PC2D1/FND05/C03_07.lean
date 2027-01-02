import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_06

namespace PC2D1.FND05.C03_07
open Enumeration Hierarchy

def REC : Set ℕ := {e | DecidableSet (W e)}

def Spec.complete : Prop :=
  sigma 3 ∅ (unary REC) ∧ ∀ A, sigma 3 ∅ (unary A) → ManyOne A REC

end PC2D1.FND05.C03_07
