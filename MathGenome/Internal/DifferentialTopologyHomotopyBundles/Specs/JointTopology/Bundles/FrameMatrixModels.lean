import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2

noncomputable section
namespace JointTopology.Bundles.FrameMatrixModels
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence
open Specs.Geo0702.Core.Principal

def admits {K G : Type} [RCLike K] [Group G] [TopologicalSpace G]
    {r : ℕ} (ρ : G →* GeneralLinear K r) : Prop :=
  ∃ (d : ℕ) (L : Manifold d .euclidean G), Nonempty (LieStructure L) ∧
    ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z)
      (f : Z → G), IsSmooth T L f ↔ ∀ v, SmoothOnBase T (fun z => ρ (f z) v) Set.univ

def statement : Prop :=
  ∀ (K : Type) [RCLike K] (r : ℕ),
    admits (MonoidHom.id (GeneralLinear K r)) ∧ admits (isometryGroup K r).subtype

end JointTopology.Bundles.FrameMatrixModels
