import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameBoundary

noncomputable section
namespace JointTopology.FrameInterior
open DiskCollar DiskFill FrameBoundary Set Filter Topology
open scoped ContDiff

/-- Extend the ambient representatives themselves. Agreement on neighborhoods
preserves the sheet tangencies on the extended arcs and the signed chart
derivative formulas on full corner neighborhoods. -/
def extensionType : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U V : Set Plane} {ψ : Plane → W d}
    {A B : Plane → Columns d},
    IsOpen U → lens ⊆ U → ContDiffOn ℝ ∞ ψ U →
    (∀ p ∈ U, Function.Injective (fderiv ℝ ψ p)) →
    IsOpen V → rim ⊆ V → ContDiffOn ℝ ∞ A V → ContDiffOn ℝ ∞ B V →
    (∀ p ∈ V, LinearIndependent ℝ (normalMap ψ p ∘ A p)) →
    (∀ t ∈ Icc (0:ℝ) 1, LinearIndependent ℝ
      (normalMap ψ (beta t) ∘ Sum.elim (A (beta t)) (B (beta t)))) →
    ∃ (O : Set Plane) (F G : Plane → Columns d),
      IsOpen O ∧ lens ⊆ O ∧ O ⊆ U ∧ ContDiffOn ℝ ∞ F O ∧ ContDiffOn ℝ ∞ G O ∧
      F =ᶠ[𝓝ˢ rim] A ∧ G =ᶠ[𝓝ˢ (beta '' Icc 0 1)] B ∧
      ∀ p ∈ O, let C := normalMap ψ p ∘ Sum.elim (F p) (G p)
        LinearIndependent ℝ C ∧ Submodule.span ℝ (range C) = ⊤

end JointTopology.FrameInterior
