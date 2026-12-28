import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DExhaustion

namespace JointTopology.HeightImmersion
open Filter Topology SmoothManifolds ModelData JetAtlas MorseData Set
universe u v

/-- In local coordinates the derivative of (h,g) has trivial kernel. -/
def immersive {n m : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold n a M} {T : Manifold m b N}
    (h : M → ℝ) (g : SmoothMaps S T) : Prop :=
  ∀ x, ∃ (c : Chart S) (d : Chart T), ∃ H G,
    IsChartExtension S h x c.val H ∧ g.val x ∈ d.val.source ∧
    ChartExtension c.val d.val g.val x G ∧
    ∀ w, fderiv ℝ H (c.val x).val w = 0 → fderiv ℝ G (c.val x).val w = 0 → w = 0

def genericType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M), IsBoundaryless S → 1 ≤ n →
    ∀ h : M → ℝ, IsMorse S h → BddBelow (range h) → (∀ t, IsCompact (sublevel h t)) →
    (∀ p, IsCritical S h p → ∀ᶠ q in nhds p, IsCritical S h q → q = p) →
    InjOn h {p | IsCritical S h p} →
    ∀ T : Manifold (2*n-1) .euclidean (Euclidean (2*n-1)),
    (∃ d : Chart T, d.val.source = univ ∧ ∀ y, (d.val y).val = y) →
    letI := smoothTopology S T
    ∃ A : Set (SmoothMaps S T), IsResidual A ∧ ∀ g ∈ A, immersive h g

end JointTopology.HeightImmersion
