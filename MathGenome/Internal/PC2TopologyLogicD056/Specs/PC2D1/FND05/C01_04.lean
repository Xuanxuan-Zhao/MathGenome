import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.TapeEncode
import Mathlib.Computability.Partrec

namespace PC2D1.FND05.C01_04

/-- Compare both the partial value and the stopping behavior at each input. -/
def Agrees (m : Tape.Machine) (p : Register.Program) : Prop :=
  ∀ x, Tape.eval m x = Register.eval p x ∧
    ((Tape.eval m x).Dom ↔ (Register.eval p x).Dom) ∧
    ((¬ (Tape.eval m x).Dom) ↔ ¬ (Register.eval p x).Dom)

namespace Spec
/-- The register-to-tape direction uses the explicit finite table constructor. -/
def translations : Prop :=
  (∀ p, Agrees (TapeEncode.compile p) p) ∧
  ∃ emit : Nat → Nat, Computable emit ∧
    ∀ m, Agrees m (Register.decodeProgram (emit (Tape.encode m)))

/-- Uniformly generate the serialized five-symbol machine from a tagged register index. -/
def compileComputable : Prop :=
  Computable (fun e => Tape.encode (TapeEncode.compile (Register.decodeProgram e)))

def equivalence : Prop :=
  ∀ f : Nat → Part Nat, (∃ m, Tape.eval m = f) ↔ (∃ p, Register.eval p = f)

def tuples : Prop :=
  ∀ {k} (f : (Fin k → Nat) → Part Nat),
    (∃ m, ∀ x, Tape.eval m (FND04.PairData.tupleT (List.ofFn x)) = f x) ↔
    ∃ e, ∀ x, Register.phiTuple e (List.ofFn x) = f x
end Spec
end PC2D1.FND05.C01_04
