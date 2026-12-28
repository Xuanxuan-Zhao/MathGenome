import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHeightValues
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DProperDouble

namespace JointTopology.GeneralPosition
open SmoothManifolds ModelData JetAtlas JetTest HeightValues DoubleData ProperDoubleData Filter Topology
universe u

/-- Use the splitting ℝ^(2n) = ℝ × ℝ^(2n-1). In source charts the map is
smooth with injective derivative, and the difference map on ordered
distinct pairs is regular at each zero. -/
def properImmersionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), IsBoundaryless S → 1 ≤ n →
    ∃ f : M → ℝ × Euclidean (2*n-1), IsProper f ∧
      (∀ x, ∃ (c : Chart S) (F : Euclidean n → ℝ × Euclidean (2*n-1)),
        x ∈ c.val.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) F (c.val x).val ∧
        (∀ᶠ y in 𝓝 x, F (c.val y).val = f y) ∧
        Function.Injective (fderiv ℝ F (c.val x).val)) ∧
      (∀ x : Fin 2 → M, DoublePair f (x 0) (x 1) →
        ∃ c : Fin 2 → Chart S, (∀ j, x j ∈ (c j).val.source) ∧
          ∃ D : Base n 2 → ℝ × Euclidean (2*n-1), Regular D (coords c x) ∧
            ∀ᶠ y in 𝓝 x, D (coords c y) = f (y 0) - f (y 1)) ∧
      ClosedLocallyFinite (images f) ∧ ClosedLocallyFinite (preimages f) ∧ TripleFree f

end JointTopology.GeneralPosition
