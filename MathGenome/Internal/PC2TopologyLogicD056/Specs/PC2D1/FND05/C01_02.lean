import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RegisterToExpr
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartBridge
import Mathlib.Computability.RE

namespace PC2D1.FND05.C01_02
open Register FND04.PairData

namespace Spec
def forward : Prop :=
  ∃ compile : ℕ → ℕ, Computable compile ∧
    (∀ {k} (s : PartialTree k) u, phi (compile s.code) u = s.packedEval u) ∧
    (∀ {k} (s : PartialTree k) (x : Fin k → ℕ),
      phiTuple (compile s.code) (List.ofFn x) = s.eval x) ∧
    ∀ c, (¬ ∃ (k : ℕ) (s : PartialTree k), s.code = c) → compile c = 0

def reverse : Prop := RegisterToExpr.translation

def equivalence : Prop :=
  ∀ {k} (f : (Fin k → ℕ) → Part ℕ),
    (∃ e, ∀ x, phiTuple e (List.ofFn x) = f x) ↔ ∃ s : PartialTree k, s.eval = f

def partialEquiv : Prop :=
  ∀ {k} (f : (Fin k → ℕ) → Part ℕ),
    (∃ e, ∀ x, phiTuple e (List.ofFn x) = f x) ↔ Partrec f

def total : Prop :=
  ∀ {k} (f : (Fin k → ℕ) → ℕ),
    (∃ e, ∀ x, phiTuple e (List.ofFn x) = Part.some (f x)) ↔ Computable f

def enumerable : Prop :=
  ∀ {k} (p : (Fin k → ℕ) → Prop),
    (∃ e, ∀ x, (phiTuple e (List.ofFn x)).Dom ↔ p x) ↔ REPred p
end Spec
end PC2D1.FND05.C01_02
