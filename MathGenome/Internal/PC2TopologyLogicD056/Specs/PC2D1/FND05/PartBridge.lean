import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartialTrees
import Mathlib.Computability.PartrecCode

namespace PC2D1.FND05.PartBridge
open Nat.Partrec FND04.PairData

def forwardSpec : Prop :=
  ∃ compile : ℕ → Code, Computable compile ∧
    ∀ {n} (s : PartialTree n) (u : ℕ), (compile s.code).eval u = s.packedEval u

def backwardSpec : Prop :=
  ∃ translate : (n : ℕ) → Code → PartialTree n,
    Computable₂ (fun n c => (translate n c).code) ∧
    ∀ n c (x : Fin n → ℕ), (translate n c).eval x = c.eval (tupleT (List.ofFn x))

def partialSpec : Prop :=
  ∀ {n} (f : (Fin n → ℕ) → Part ℕ), (∃ s : PartialTree n, s.eval = f) ↔ Partrec f

def totalSpec : Prop :=
  ∀ {n} (f : (Fin n → ℕ) → ℕ),
    (∃ s : PartialTree n, ∀ x, s.eval x = Part.some (f x)) ↔ Computable f

end PC2D1.FND05.PartBridge
