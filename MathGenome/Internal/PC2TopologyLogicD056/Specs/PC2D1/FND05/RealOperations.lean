import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_01

namespace PC2D1.FND05.RealOperations
open MetricNames RationalCodes Enumeration FND04.PairData
noncomputable section

def lower (x : ℝ) : Set ℕ := {i | center i < x}
def upper (x : ℝ) : Set ℕ := {i | x < center i}

/-- Two streams given as one stream of pairs. -/
def inputs (p q : Name) := graph (fun n => pairT (p n) (q n))

def cutsSpec : Prop :=
  (∀ x, ComputablePoint center x ↔ CE (lower x) ∧ CE (upper x)) ∧
  (∃ l u, ∀ x p, Valid center p x →
    Oracle.enumerates l (graph p) (lower x) ∧ Oracle.enumerates u (graph p) (upper x)) ∧
  (∃ e, ∀ x p q, entries p = lower x → entries q = upper x →
    ∃ r, Oracle.computes e (inputs p q) r ∧ Valid center r x)

def Effective (f : ℝ → ℝ → ℝ) (D : ℝ → Prop := fun _ => True) : Prop :=
  (∃ e, ∀ x y p q, Valid center p x → Valid center q y → D y →
    ∃ r, Oracle.computes e (inputs p q) r ∧ Valid center r (f x y)) ∧
  ∀ x y, ComputablePoint center x → ComputablePoint center y → D y →
    ComputablePoint center (f x y)

def arithmeticSpec : Prop :=
  Effective (· + ·) ∧ Effective (· - ·) ∧ Effective (· * ·) ∧
  Effective (· / ·) (fun y => y ≠ 0) ∧ Effective max ∧ Effective min ∧
  (∃ e, ∀ x p, Valid center p x →
    ∃ r, Oracle.computes e (graph p) r ∧ Valid center r |x|) ∧
  ∀ x, ComputablePoint center x → ComputablePoint center |x|

def comparisonSpec : Prop :=
  ∃ e, ∀ x y p q, Valid center p x → Valid center q y →
    ((Oracle.phi e (inputs p q) 0).Dom ↔ x < y)

end
end PC2D1.FND05.RealOperations
