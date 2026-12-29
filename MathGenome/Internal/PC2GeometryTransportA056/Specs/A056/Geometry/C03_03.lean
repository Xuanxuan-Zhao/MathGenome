import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Compactness.Compact
import Mathlib.Basic.Real.Basic

namespace A056.Geometry.C03_03Spec

universe u v w

/-- Use an arbitrary origin in the affine space P to state convexity in its
direction space V. The topology is needed only for the second alternative. -/
def helly : Prop :=
  ∀ {V : Type u} {P : Type v} {ι : Type w}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddTorsor V P] [TopologicalSpace P] (o : P) (C : ι → Set P),
    (∀ i, Convex ℝ ((fun v : V => v +ᵥ o) ⁻¹' C i)) →
    (∀ s : Finset ι, s.card ≤ Module.finrank ℝ V + 1 →
      (⋂ i ∈ s, C i).Nonempty) →
    (Finite ι ∨ ((∀ i, IsClosed (C i)) ∧ ∃ k, IsCompact (C k))) →
    (⋂ i, C i).Nonempty

end A056.Geometry.C03_03Spec
