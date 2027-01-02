import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact

noncomputable section
open Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.KernelCauchy
open Geometry RicciFlow

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  ∀ (_V : ∀ t, Volume (g t)) (_q : M) (φ : M → ℝ), ScalarOn M univ φ →
    (∃ u : ℝ → M → ℝ, ConjugateHeat g (Icc a b) u ∧ ∀ x, u b x = φ x) ∧
    (∃ h : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => h p.1 p.2) (Icc a b ×ˢ univ) ∧
      (∀ x, h a x = φ x) ∧
      ∀ t ∈ Icc a b, ∀ x,
        HasDerivWithinAt (fun s => h s x) (laplacian (g t) (h t) x) (Icc a b) t)

end IndexGeometry.GEO12.KernelCauchy
