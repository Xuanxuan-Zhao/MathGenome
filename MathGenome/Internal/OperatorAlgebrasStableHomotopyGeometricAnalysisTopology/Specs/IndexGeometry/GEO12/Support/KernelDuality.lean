import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.KernelDuality
open RicciFlow Geometry KernelCompact
local instance (M : Manifold) : MeasurableSpace M := borel M

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ConnectedSpace M →
  ∀ (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b → IsFlow g (Icc a b) →
  ∀ (V : ∀ t, Volume (g t)) (_q : M),
  (∀ (J : Set ℝ), J = Icc a b ∨ J = Ico a b →
    ∀ u, ConjugateHeat g J u →
    (∀ h ht : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => h p.1 p.2) (J ×ˢ univ) →
      (∀ t ∈ J, ∀ x, HasDerivWithinAt (fun s => h s x) (ht t x) J t) →
      ∀ t ∈ J, HasDerivWithinAt (fun s => test V u (h s) s)
        (test V u (ht t - laplacian (g t) (h t)) t) J t) ∧
    (∀ φ : M → ℝ, ScalarOn M univ φ → ∀ t ∈ J,
      HasDerivWithinAt (test V u φ) (-test V u (laplacian (g t) φ) t) J t)) ∧
  (∀ φ : M → ℝ, ScalarOn M univ φ →
    ∃ C : ℝ, ∀ t ∈ Ico a b, ∀ x, ‖laplacian (g t) φ x‖ ≤ C) ∧
  (∀ u, ConjugateHeat g (Icc a b) u → (∫ x, u b x ∂(V b).measure.μ) = 1 →
    ∀ t ∈ Icc a b, (∫ x, u t x ∂(V t).measure.μ) = 1)

end IndexGeometry.GEO12.KernelDuality
