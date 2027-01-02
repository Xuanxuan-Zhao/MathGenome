import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Hierarchy
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.C03_05
open Enumeration Hierarchy

def EMP : Set ℕ := {e | W e = ∅}
def TOT : Set ℕ := {e | W e = Set.univ}
def FIN : Set ℕ := {e | (W e).Finite}

def complete (C : Set ℕ → Prop) (B : Set ℕ) : Prop :=
  C B ∧ ∀ A, C A → ManyOne A B

namespace Spec
def emptiness : Prop := complete (fun A => Hierarchy.pi 1 ∅ (unary A)) EMP
def totality : Prop := complete (fun A => Hierarchy.pi 2 ∅ (unary A)) TOT
def finiteness : Prop := complete (fun A => sigma 2 ∅ (unary A)) FIN
end Spec
end PC2D1.FND05.C03_05
