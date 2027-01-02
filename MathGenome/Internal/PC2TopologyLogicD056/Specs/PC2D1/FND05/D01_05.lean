import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02

namespace PC2D1.FND05.D01_05
open Oracle Enumeration

def Low (A : Set ℕ) := turingEquiv (jump A) Oracle.K

def Split (C B A D : Set ℕ) : Prop :=
  CE A ∧ CE D ∧ Disjoint A D ∧ C = A ∪ D ∧ Low A ∧ Low D ∧
  ¬ turingLE B A ∧ ¬ turingLE B D ∧
  turingLE A C ∧ turingLE D C ∧ turingEquiv (join A D) C

def Intermediate (A C : Set ℕ) : Prop :=
  turingLE ∅ A ∧ ¬ turingLE A ∅ ∧ turingLE A C ∧ ¬ turingLE C A

def Expected : Prop :=
  (∀ C B, CE C → CE B → ¬ DecidableSet B → ∃ A D, Split C B A D) ∧
  (∀ C, CE C → ¬ DecidableSet C → ∃ A D,
    Split C C A D ∧ Intermediate A C ∧ Intermediate D C) ∧
  (∃ A D, Low A ∧ Low D ∧ turingEquiv (join A D) Oracle.K ∧
    turingEquiv (jump (join A D)) (jump Oracle.K) ∧ ¬ Low (join A D))

end PC2D1.FND05.D01_05
