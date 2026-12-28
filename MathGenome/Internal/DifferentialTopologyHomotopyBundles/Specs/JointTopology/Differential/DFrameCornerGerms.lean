import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameBoundary

namespace JointTopology.DFrameCornerGerms
open SmoothManifolds ModelData PairData DiskCollar FrameBoundary Set Filter Topology RegularLevelData
open scoped ContDiff

def cornerGermsType : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold (d+1) a M} {L : Axis} {T : Ambient (d+1)},
    IsClosedManifold S → 2 ≤ d → HasStandardEuclideanChart L →
    HasStandardEuclideanChart T → ∀ {f : M → W d}, IsSmoothImmersion S T f →
    ∀ {g h : SmoothMaps L S} {U : Set Plane} {ψ : Plane → W d},
    Collar T f g h U ψ →
    ∃ G H : Plane → Columns d, ∀ r : ℝ, r = 0 ∨ r = 1 →
      cornerFrames f g h ψ G H r ∧
      (∀ᶠ p in 𝓝 (alpha r), ContDiffAt ℝ ∞ G p ∧ ContDiffAt ℝ ∞ H p) ∧
      ∀ᶠ t in 𝓝 r,
        let b : Fin (d+1) → W d := Fin.cons (deriv (f ∘ arc g) t) (G (alpha t))
        let c : Fin (d+1) → W d := Fin.cons (deriv (f ∘ arc h) t) (H (beta t))
        (LinearIndependent ℝ b ∧ ∀ K, sheetRange S T f (arc g t) K →
          Submodule.span ℝ (range b) = K) ∧
        (LinearIndependent ℝ c ∧ ∀ K, sheetRange S T f (arc h t) K →
          Submodule.span ℝ (range c) = K)

end JointTopology.DFrameCornerGerms
