import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.ContinuousMap.Compact

namespace Specs.JointExpansions.AN13

/-- Theorem 3.3. The scalar map of a complex subalgebra supplies all constants.
The star operation is pointwise complex conjugation. -/
def complexStoneWeierstrass : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (A : Subalgebra ℂ C(K, ℂ)), A.SeparatesPoints →
    (∀ f ∈ A, star f ∈ A) →
    ∀ (g : C(K, ℂ)) (ε : ℝ), 0 < ε → ∃ f ∈ A, ‖f - g‖ < ε

end Specs.JointExpansions.AN13
