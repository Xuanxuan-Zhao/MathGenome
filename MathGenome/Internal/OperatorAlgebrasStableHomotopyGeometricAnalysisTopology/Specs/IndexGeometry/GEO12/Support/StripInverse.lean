import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow
import Mathlib.Geometry.Manifold.Diffeomorph

open scoped Manifold ContDiff Topology
open Filter Set IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow
namespace Specs.IndexGeometry.GEO12.StripInverse

def inverse_familyType : Prop :=
  ∀ {M N : IndexGeometry.GEO12.Manifold} {m : ℕ} {a b : ℝ} {G : ℝ → N → Ambient m}
    {π : Ambient m → M}, Closed M → Closed N → a < b → closedMCF (Icc a b) G →
    (∀ y : N, ∀ᶠ z in 𝓝 (G a y), ContMDiffAt 𝓘(ℝ, Ambient m) M.model ∞ π z) →
    ∀ e : Diffeomorph N.model M.model N M ∞, (∀ y, π (G a y) = e y) →
    ∃ c ∈ Ioc a b, ∃ φ : ℝ → Diffeomorph M.model N.model M N ∞,
      (∀ t ∈ Icc a c, ∀ x : M, π (G t (φ t x)) = x) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) N.model ∞
        (fun p : ℝ × M => φ p.1 p.2) (Icc a c ×ˢ univ)

end Specs.IndexGeometry.GEO12.StripInverse
