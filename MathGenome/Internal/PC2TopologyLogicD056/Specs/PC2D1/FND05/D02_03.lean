import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.SparseSum
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DigitObstructions

namespace PC2D1.FND05.D02_03
open MetricNames RationalCodes Enumeration RealOperations DigitObstructions Filter Topology
noncomputable section

def Semi (R : ℝ → ℝ → Prop) : Prop :=
  ∃ e, ∀ x y p q, Valid center p x → Valid center q y →
    ((Oracle.phi e (inputs p q) 0).Dom ↔ R x y)

def operationsSpec : Prop :=
  cutsSpec ∧ RealOperations.arithmeticSpec ∧ Semi (· < ·) ∧ ¬ Semi (· = ·) ∧
    ¬ Semi (· ≤ ·) ∧ ¬ Semi (· ≥ ·)

def decimalSpec : Prop :=
  obstructionSpec ∧ reverseSpec ∧
  ¬ ∃ e, ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ p, Valid center p x →
    ∃ d, Oracle.computes e (graph p) d ∧ Decimal d x

def speckerSpec : Prop :=
  ∃ r : ℕ → ℚ, Computable (fun n => code (r n)) ∧ StrictMono r ∧
    (∀ n, r n ∈ Set.Icc (0 : ℚ) 2) ∧
    ∃ x : ℝ, Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x) ∧
      ¬ ComputablePoint center x ∧
      (¬ ∃ m : ℕ → ℕ, Computable m ∧ ∀ k n, m k ≤ n → dist (r n : ℝ) x ≤ error k) ∧
      (¬ ∃ m : ℕ → ℕ, Computable m ∧ ∀ k i j, m k ≤ i → m k ≤ j →
        dist (r i : ℝ) (r j : ℝ) ≤ error k)

end
end PC2D1.FND05.D02_03
