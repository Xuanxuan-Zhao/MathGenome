import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RealOperations
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace PC2D1.FND05.SparseSum
open MetricNames RationalCodes Enumeration Filter Topology
noncomputable section
open scoped Classical

def weight (e : ℕ) : ℚ := (4 ^ (e+1) : ℚ)⁻¹
def digit (A : Set ℕ) (e : ℕ) : ℚ := if e ∈ A then 2 * weight e else 0
def seen (p : Name) (n : ℕ) : Set ℕ := {e | ∃ s < n, p s = e+1}
def partialSum (A : Set ℕ) (n : ℕ) : ℚ := ∑ e ∈ Finset.range n, digit A e
def stage (p : Name) (n : ℕ) := code (partialSum (seen p n) n)
def value (A : Set ℕ) : ℝ := ∑' e, (digit A e : ℝ)
def residual (A : Set ℕ) (e : ℕ) := value A - (partialSum A e : ℝ)

def approximationSpec : Prop :=
  (∃ i, ∀ p, Oracle.computes i (graph p) (stage p)) ∧
  (∀ p, Computable p → Computable (stage p)) ∧
  ∀ p A, entries p = A →
    Monotone (fun n => rat (stage p n)) ∧
    (∀ n, rat (stage p n) ∈ Set.Icc (0 : ℚ) 1) ∧
    value A ∈ Set.Icc (0 : ℝ) 1 ∧
    HasSum (fun e => (digit A e : ℝ)) (value A) ∧
    Tendsto (fun n => center (stage p n)) atTop (𝓝 (value A))

def gapSpec : Prop := ∀ A e,
  (e ∉ A → residual A e ≤ (2/3 : ℝ) * weight e) ∧
  (e ∈ A → 2 * (weight e : ℝ) ≤ residual A e)

def recoverySpec : Prop :=
  ∃ (i : ℕ) (decode : Name → Name), (∀ p, Oracle.computes i (graph p) (decode p)) ∧
    (∀ p, Computable p → Computable (decode p)) ∧
    ∀ A p, Valid center p (value A) → ∀ e, decode p e = if e ∈ A then 1 else 0
end
end PC2D1.FND05.SparseSum
