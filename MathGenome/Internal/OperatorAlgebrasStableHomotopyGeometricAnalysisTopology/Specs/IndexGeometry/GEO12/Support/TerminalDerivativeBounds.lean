import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TerminalEntropy

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.TerminalEntropy
open Geometry

def derivativeBoundsType : Prop := ForKernels fun {M g} _ _ b q u =>
  ∀ X : E M.dim → M, X 0 = q →
    (∀ᶠ y in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ X y) →
    (∃ L : E M.dim ≃L[ℝ] Model M, (∀ v w, (g b).g q (L v) (L w) = ⟪v,w⟫_ℝ) ∧
      HasFDerivAt (Sobolev.chart q ∘ X) (L : E M.dim →L[ℝ] Model M) 0) →
    ∀ K : Set (ℝ × E M.dim), IsCompact K → K ⊆ Ioi 0 ×ˢ univ →
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ p ∈ K, ‖iteratedFDeriv ℝ k (scaled b u X ε) p‖ ≤ C

end IndexGeometry.GEO12.TerminalEntropy
