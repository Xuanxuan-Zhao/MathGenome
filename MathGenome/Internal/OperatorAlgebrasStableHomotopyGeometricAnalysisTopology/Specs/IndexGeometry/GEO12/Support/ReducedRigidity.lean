import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SolitonFlow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A02

noncomputable section
open scoped Manifold ContDiff
open Set IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.Pointed IndexGeometry.GEO12.ReducedLimit
open IndexGeometry.GEO12.Pullback IndexGeometry.GEO12.SolitonFlow
namespace IndexGeometry.GEO12.ReducedRigidity
variable {M : Manifold}

def bracket (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) :=
  ∀ t < (0 : ℝ), ∀ x, (-t) * (2 * laplacian (g t) (f t) x -
    gradSq (g t) (f t) x + scalar (g t) x) + f t x - M.dim = 0

def equation (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) :=
  ∀ t < (0 : ℝ), ∀ (x : M) (v w : Tangent M x),
    ricci (g t) x v w + MetricVariation.hess (g t) (f t) x v w =
      (g t).g x v w / (2 * (-t))

def canonical (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ) :=
  ∀ a b : ℝ, a < b → b < 0 → ∀ s ∈ Icc a b,
    ∃ φ : ℝ → Auto M, Generates (Icc a b) (drift g f) φ ∧
      (∀ x, φ s x = x) ∧ Family (Icc a b) (fun t => (φ t).symm) ∧
      ∀ t ∈ Icc a b, Similar g (fun u => -u) s t (φ t)

end IndexGeometry.GEO12.ReducedRigidity

namespace Specs.IndexGeometry.GEO12.ReducedRigidity
open _root_.IndexGeometry.GEO12.ReducedRigidity

/-- The complete pointed limit inherits bounded curvature on compact negative
time strips from the rescaled Type I bound. Only the limit parts of the
Gaussian estimates and mass convergence enter here. -/
def rigidity : Prop :=
  ∀ (M : Manifold) (q : M) (g : ℝ → RiemannianMetric M) (f : ℝ → M → ℝ),
  ConnectedSpace M → M.model.boundary M = ∅ → IsFlow g (Iio 0) →
  (∀ t < (0 : ℝ), completeMetric (g t)) →
  (∀ a b : ℝ, a < b → b < 0 → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, rmNorm (g t) x ≤ C) →
  identities g q f → ∀ U : ∀ t, Volume (g t),
  (∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 → ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ s ∈ I, gaussianBound (U s) q s (f s) A c) →
  (∃ m ∈ Ioc (0 : ℝ) 1, ∀ s < (0 : ℝ), massAt (U s) (-s) (f s) = m) →
    ConjugateHeat g (Iio 0) (fun t => density (-t) (f t)) ∧
    (∀ t < (0 : ℝ), ∀ x, 0 < density (-t) (f t) x) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (Iio 0 ×ˢ univ) ∧
    _root_.IndexGeometry.GEO12.ReducedRigidity.bracket g f ∧ equation g f ∧ canonical g f
end Specs.IndexGeometry.GEO12.ReducedRigidity
