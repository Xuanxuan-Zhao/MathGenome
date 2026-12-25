import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Simulation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Queries

namespace Specs.JointGeometry.CounterEncoding

open BinaryModel CounterQueries WordDefs
open JointGeometry.CounterMachine (Program)
open JointGeometry.CounterMachine.Simulation.Spec (Forward)

noncomputable section

/-- A binary instance presents the given rules and endpoints up to letter renaming
and rule order. The permutation records all rule occurrences. -/
def Represents {Q : Type} [Finite Q] (r : ℕ) (P : Program Q)
    (a : ReplacementInput) : Prop :=
  ∃ e : QueryAlphabet r Q ≃ Fin a.arity,
    a.ruleValues.Perm ((queryRules r P).map fun (u, v) =>
      (u.embDomain e.toEmbedding, v.embDomain e.toEmbedding)) ∧
    a.left.value = (queryWord (Q := Q) r false).embDomain e.toEmbedding ∧
    a.right.value = (queryWord (Q := Q) r true).embDomain e.toEmbedding

def RepresentsType := ∀ {Q : Type} [Finite Q], ℕ → Program Q → ReplacementInput → Prop

def QuerySize : Prop :=
  ∀ {Q : Type} [Fintype Q] (r : ℕ) (P : Program Q),
    Fintype.card (QueryAlphabet r Q) = 10 * (r + 1) + 3 * (Fintype.card Q + 6) + 3 ∧
    (queryRules r P).length ≤ 4 + 10 * r + 4 * Fintype.card Q + 12 ∧
    (∀ v ∈ queryRules r P, length v.1 ≤ 5 ∧ length v.2 ≤ 5) ∧
    ∀ b : Bool, length (queryWord (Q := Q) r b) = 1

def RenamingCorrect : Prop :=
  ∀ {Q : Type} [Finite Q] (r : ℕ) (P : Program Q) (a : ReplacementInput),
    Represents r P a →
    (a.Accepts ↔ Joined (queryRules r P) (queryWord r false) (queryWord r true))

/-- The output is the actual binary code of the query system of the compiled
input program. The compiler, level polynomial and transducer are uniform in
the input and independent of the language whose decider is being compiled. -/
def PolynomialEncoding : Prop :=
  ∀ (m : Machine 1) (p : Polynomial ℕ),
    ∃ (r : Polynomial ℕ) (C : ℕ) (Q : ℕ → Type) (fintype : ∀ n, Fintype (Q n)),
      letI (n : ℕ) : Fintype (Q n) := fintype n
      ∃ (compile : ∀ x : Bits, Program (Q x.length)) (f : Bits → Bits),
        PolyTimeComputable f ∧
        (∀ n, Fintype.card (Q n) ≤ C * (n + 1)) ∧
        ∀ x : Bits, ∃ a : ReplacementInput,
          let P := compile x
          let level := r.eval x.length
          Represents level P a ∧ a.HasBoundedSides 5 ∧
          a.arity = 10 * (level + 1) + 3 * (Fintype.card (Q x.length) + 6) + 3 ∧
          a.rules.length ≤ 4 + 10 * level + 4 * Fintype.card (Q x.length) + 12 ∧
          f x = encodeReplacement a ∧ readReplacement (f x) = some (a, []) ∧
          ∀ L : Language, DecidesInSpace m L (fun n => 2 ^ p.eval n) →
            (Forward P (Amplifier.exponent level)
              (JointGeometry.CounterMachine.Spec.initialConfig P)
              (JointGeometry.CounterMachine.Spec.acceptingConfig P) ↔ L x)

end
end Specs.JointGeometry.CounterEncoding
