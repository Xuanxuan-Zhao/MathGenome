import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandTubes

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter JointTopology.HandleData
namespace IndexGeometry.TOP08.LayerArcTube
open Geometry BandTubeSpec

/-- Only the axis condition is one-sided. Smoothness holds in ambient coordinates. -/
def EndChart {M : Space} {q r : ℕ} (α : unitInterval → M)
    (f : Coord q r → M) (s : unitInterval) : Prop :=
  (∀ᶠ z in 𝓝 ((s.val,0,0) : Coord q r), ContMDiffAt 𝓘(ℝ,Coord q r) M.model ∞ f z) ∧
  Function.Bijective (mfderiv 𝓘(ℝ,Coord q r) M.model f (s.val,0,0)) ∧
  ∀ᶠ t in 𝓝 s, f (t.val,0,0) = α t

def tubeType : Prop :=
  ∀ {M : Space} {q r : ℕ}, M.model.boundary M = ∅ → M.dim = q+(r+1) →
    2 ≤ q → 2 ≤ r → 5 ≤ M.dim →
    ∀ (c : BandArcSpec.Interval) (α : unitInterval → M),
    GEO12.Embedding (BandArcSpec.segment c) M α →
    ∀ f g : Coord q r → M, EndChart α f 0 → EndChart α g 1 →
    ∃ (δ : ℝ) (w : Coord q r → M) (L : V r ≃ₗ[ℝ] V r),
      0 < δ ∧ (∀ t : unitInterval, w (t.val,0,0) = α t) ∧
      w =ᶠ[𝓝 (0 : Coord q r)] f ∧
      (∀ᶠ z in 𝓝 ((1,0,0) : Coord q r), w z = g (z.1,z.2.1,L z.2.2)) ∧
      ContMDiffOn 𝓘(ℝ,Coord q r) M.model ∞ w (box q r δ) ∧
      (∀ z ∈ box q r δ, Function.Bijective (mfderiv 𝓘(ℝ,Coord q r) M.model w z)) ∧
      Topology.IsOpenEmbedding ((box q r δ).domRestrict w)
end IndexGeometry.TOP08.LayerArcTube
