import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Specs.OrdinaryV89.ApCompact

universe u v

def compactIffSeqCompactType : Prop :=
  ∀ (X : Type u) [MetricSpace X] (s : Set X), IsCompact s ↔ IsSeqCompact s

def finiteNetType : Prop :=
  ∀ (X : Type u) [MetricSpace X] (s : Set X), IsCompact s →
    ∀ ε : ℝ, 0 < ε → ∃ t ⊆ s, Set.Finite t ∧ s ⊆ ⋃ x ∈ t, Metric.ball x ε

def lebesgueNumberType : Prop :=
  ∀ (X : Type u) [MetricSpace X] (s : Set X) (U : Set (Set X)),
    IsCompact s → (∀ V ∈ U, IsOpen V) → s ⊆ ⋃₀ U →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, ∃ V ∈ U, Metric.ball x δ ⊆ V

/-- The coordinate numbered `j` in the paper has Lean index `j - 1`. -/
noncomputable def productDistanceValue {X : ℕ → Type u} [∀ n, MetricSpace (X n)]
    (x y : ∀ n, X n) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * min 1 (dist (x n) (y n))

def productDistanceType :=
  ∀ {X : ℕ → Type u} [∀ n, MetricSpace (X n)], (∀ n, X n) → (∀ n, X n) → ℝ

def productDistanceSummableType : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, MetricSpace (X n)] (x y : ∀ n, X n),
    Summable (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 1) * min 1 (dist (x n) (y n)))

def compactProductType : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)],
    ∃ m : MetricSpace (∀ n, X n),
      (∀ x y, @dist _ m.toDist x y = productDistanceValue x y) ∧
      m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (∀ n, X n)) ∧
      @CompactSpace (∀ n, X n) m.toUniformSpace.toTopologicalSpace

def uniformContinuousType : Prop :=
  ∀ (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] [CompactSpace X]
    (f : X → Y), Continuous f → UniformContinuous f

end Specs.OrdinaryV89.ApCompact
