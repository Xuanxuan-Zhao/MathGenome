import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameBoundary

namespace JointTopology.DFrameSignedPatch
open FrameBoundary
open SmoothManifolds ModelData TangentData OrientationData OrientationCoverData
  DifferentialData DoubleData DiskCollar PairData Set Filter Topology Module RegularLevelData
open scoped ContDiff

def patchType : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)},
    IsClosedManifold S → 2 ≤ d → HasStandardEuclideanChart L →
    HasStandardEuclideanChart T → ∀ {f : M → W d}, IsSmoothImmersion S T f →
    ∀ {g h : SmoothMaps L S} {U : Set Plane} {ψ : Plane → W d},
    Collar T f g h U ψ →
    ∀ G H : Plane → Columns d,
    (∀ r : ℝ, r = 0 ∨ r = 1 → cornerFrames f g h ψ G H r ∧
      ∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ G p ∧ ContDiffAt ℝ ∞ H p) →
    ∀ ε δ : ℝ → Fin d → ℝ,
    (∀ r : ℝ, r = 0 ∨ r = 1 →
      (∀ i, ε r i = 1 ∨ ε r i = -1) ∧ (∀ i, δ r i = 1 ∨ δ r i = -1)) →
    ∃ G' H' : Plane → Columns d, ContDiff ℝ ∞ G' ∧ ContDiff ℝ ∞ H' ∧
      ∀ r : ℝ, r = 0 ∨ r = 1 → cornerFrames f g h ψ G' H' r ∧
        ∀ᶠ p in 𝓝 (alpha r), G' p = (fun i => ε r i • G p i) ∧
          H' p = (fun i => δ r i • H p i)

end JointTopology.DFrameSignedPatch
