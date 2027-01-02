import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Cauchy

open Filter Set Topology

namespace Specs.PC2D1.TOP01

universe u

def compact_iff_subsequence : Prop :=
  ∀ (X : Type u) [MetricSpace X], CompactSpace X ↔
    ∀ x : ℕ → X, ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a)

def compact_iff_complete_totallyBounded : Prop :=
  ∀ (X : Type u) [MetricSpace X], CompactSpace X ↔
    CompleteSpace X ∧ TotallyBounded (univ : Set X)

def complete_iff_cauchy_converges : Prop :=
  ∀ (X : Type u) [MetricSpace X], CompleteSpace X ↔
    ∀ x : ℕ → X, CauchySeq x → ∃ a : X, Tendsto x atTop (𝓝 a)

def totallyBounded_iff_ball_cover : Prop :=
  ∀ (X : Type u) [MetricSpace X], TotallyBounded (univ : Set X) ↔
    ∀ ε : ℝ, 0 < ε → ∃ t : Set X, t.Finite ∧ univ ⊆ ⋃ y ∈ t, Metric.ball y ε

end Specs.PC2D1.TOP01
