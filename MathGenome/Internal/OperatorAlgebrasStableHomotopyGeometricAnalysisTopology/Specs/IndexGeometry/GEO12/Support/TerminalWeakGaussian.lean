import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TerminalEntropy

noncomputable section
open MeasureTheory Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.TerminalWeakGaussian
open Geometry TerminalEntropy

def weakType : Prop := ForKernels fun {M g} _ _ b q u =>
  ∀ X : E M.dim → M, X 0 = q →
    (∀ᶠ y in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ X y) →
    (∃ L : E M.dim ≃L[ℝ] Model M, (∀ v w, (g b).g q (L v) (L w) = ⟪v,w⟫_ℝ) ∧
      HasFDerivAt (Sobolev.chart q ∘ X) (L : E M.dim →L[ℝ] Model M) 0) →
    ∀ s : ℝ, 0 < s → ∀ φ : E M.dim → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun ε => ∫ y, φ y * scaled b u X ε (s,y)) (𝓝[>] (0 : ℝ))
        (𝓝 (∫ y, φ y * gaussian (s,y)))

end IndexGeometry.GEO12.TerminalWeakGaussian
