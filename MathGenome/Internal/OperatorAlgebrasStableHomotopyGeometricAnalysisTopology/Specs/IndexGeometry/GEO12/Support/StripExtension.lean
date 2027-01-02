import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow

open scoped Manifold ContDiff Topology
open Filter Set IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow
namespace Specs.IndexGeometry.GEO12.StripExtension

def local_extensionType : Prop :=
  ∀ {M : IndexGeometry.GEO12.Manifold} {m : ℕ} {a b : ℝ} {F : ℝ → M → Ambient m}
    {z : ℝ × M}, Closed M → a < b →
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞
      (Function.uncurry F) (Icc a b ×ˢ univ) →
    z ∈ Icc a b ×ˢ (univ : Set M) →
    ∃ H : ℝ × M → Ambient m,
      (∀ᶠ y in 𝓝 z, ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, Ambient m) ∞ H y) ∧
      H =ᶠ[𝓝[Icc a b ×ˢ univ] z] Function.uncurry F

end Specs.IndexGeometry.GEO12.StripExtension
