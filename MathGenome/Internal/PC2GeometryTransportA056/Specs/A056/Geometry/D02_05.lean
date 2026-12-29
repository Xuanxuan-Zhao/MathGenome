import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEllipsoids
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped Pointwise
open Module
namespace A056.Geometry.D02_05Spec

/-- The preimage under the subspace inclusion is the section viewed inside W. -/
def dvoretzky_sections : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ K : ConvexBody (E n),
    (interior (K : Set (E n))).Nonempty →
    (K : Set (E n)) = -(K : Set (E n)) →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ W : Submodule ℝ (E n),
      max 1 ⌊c * ε ^ 2 * Real.log ((n : ℝ) + 1) / Real.log (1 + 20 / ε)⌋₊ ≤
        finrank ℝ W ∧
      ∃ Q : Set W, IsCenteredEllipsoid Q ∧
        Q ⊆ Subtype.val ⁻¹' (K : Set (E n)) ∧
        Subtype.val ⁻¹' (K : Set (E n)) ⊆ (1 + ε) • Q

end A056.Geometry.D02_05Spec
