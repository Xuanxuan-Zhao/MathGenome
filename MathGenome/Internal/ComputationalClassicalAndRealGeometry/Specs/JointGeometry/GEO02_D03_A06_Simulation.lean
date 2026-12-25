import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BinaryModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Levels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Stacks

namespace JointGeometry.CounterMachine.Simulation

open Specs.JointGeometry

namespace Spec

/-- A finite forward execution of the compiled program. Every configuration,
including its endpoints, satisfies the common counter bound. -/
def Forward {Q : Type} [Finite Q] (P : Program Q) (E : Nat)
    (a z : Configuration Q) : Prop :=
  Stack.Trace P (some E) (fun c => CounterMachine.Spec.bounded c E) a z

/-- A fixed single-tape decider compiles to three-counter programs whose number
of control states is linear in the length of the binary input. The polynomial
giving the amplifier level is uniform in the input. The run from zero reaches
a halt within the common bound on both answers, and reaches the designated
zero accepting configuration exactly for inputs in the language. -/
def Simulation : Prop :=
  ∀ (m : BinaryModel.Machine 1) (L : BinaryModel.Language) (p : Polynomial ℕ),
    BinaryModel.DecidesInSpace m L (fun n => 2 ^ p.eval n) →
    ∃ (r : Polynomial ℕ) (C : ℕ) (Q : ℕ → Type) (fintype : ∀ n, Fintype (Q n)),
      letI (n : ℕ) : Fintype (Q n) := fintype n
      ∃ (compile : ∀ x : BinaryModel.Bits, Program (Q x.length)),
        (∀ n, Fintype.card (Q n) ≤ C * (n + 1)) ∧
        ∀ x : BinaryModel.Bits,
          let P := compile x
          let E := Amplifier.exponent (r.eval x.length)
          (∃ (t : ℕ) (answer : Bool) (z : Configuration (Q x.length)),
            m.haltsAt x t answer ∧
            Forward P E (CounterMachine.Spec.initialConfig P) z ∧
            P.instruction z.state = none ∧
            (answer = true → z = CounterMachine.Spec.acceptingConfig P) ∧
            (answer = false → z.state ≠ P.accepting)) ∧
          (Forward P E (CounterMachine.Spec.initialConfig P)
            (CounterMachine.Spec.acceptingConfig P) ↔ L x)

end Spec

end JointGeometry.CounterMachine.Simulation
