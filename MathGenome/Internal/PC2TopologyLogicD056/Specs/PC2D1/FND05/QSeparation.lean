import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.QSeparation
open FND04 Arithmetic HilbertSyntax Enumeration

def first (e d : ℕ) (x : Fin 1 → ℕ) (b : ℕ) : Prop :=
  ∃ s, ((BoundedRun.H e (x 0) s = 1 ∧ b = 0) ∨
        (BoundedRun.H d (x 0) s = 1 ∧ b = 1)) ∧
    ∀ i < s, BoundedRun.H e (x 0) i ≠ 1 ∧ BoundedRun.H d (x 0) i ≠ 1

def Spec.graph : Prop :=
  ∀ e d, Disjoint (W e) (W d) →
    (∀ x b, first e d x b ↔ (x 0 ∈ W e ∧ b = 0) ∨ (x 0 ∈ W d ∧ b = 1)) ∧
    ∃ g, C03_02.Represents 1 (first e d) g

def Spec.separation : Prop :=
  ∀ A B : Set ℕ, CE A → CE B → Disjoint A B →
    ∃ a : Fm [], (∀ i ∈ a.fv, i = 1) ∧
      ∀ n, (n ∈ A → Derives (Q []) (a.inst 1 (numeral n))) ∧
           (n ∈ B → Derives (Q []) (a.inst 1 (numeral n)).neg)

end PC2D1.FND05.QSeparation
