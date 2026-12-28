import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiskCollar

namespace JointTopology.DFrameSheetTangency
open SmoothManifolds PairData DiskCollar RegularLevelData
open scoped ContDiff

def tangentRangeType : Prop :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold (d+1) a M} {T : Ambient (d+1)},
    2 ≤ d → HasStandardEuclideanChart T →
    ∀ {f : M → World (d+1)}, IsSmoothImmersion S T f →
    ∀ {X : DiskCollar.Block (d+1) → M} {z : DiskCollar.Block (d+1)},
    ContinuousAt X z → ContDiffAt ℝ ∞ (f ∘ X) z →
    ∀ {K : Submodule ℝ (World (d+1))}, sheetRange S T f (X z) K →
    LinearMap.range (fderiv ℝ (f ∘ X) z).toLinearMap ≤ K ∧ Module.finrank ℝ K = d+1

end JointTopology.DFrameSheetTangency
