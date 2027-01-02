import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BoundedRun
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartialTrees

namespace PC2D1.FND05.RegisterToExpr
open Register FND04.PairData

/-- The input numbers are the arity and a program index (any padding tag).
The output code is computed uniformly, including at arity zero. -/
def translation : Prop :=
  ∃ compile : (k : ℕ) → ℕ → PartialTree k,
    Primrec₂ (fun k e => (compile k e).code) ∧
    (∀ k e (x : Fin k → ℕ),
      (compile k e).eval x = phi e (tupleT (List.ofFn x))) ∧
    (∀ k (p : Program) tag (x : Fin k → ℕ),
      (compile k (encodeProgram p tag)).eval x = Register.eval p (tupleT (List.ofFn x)))

end PC2D1.FND05.RegisterToExpr
