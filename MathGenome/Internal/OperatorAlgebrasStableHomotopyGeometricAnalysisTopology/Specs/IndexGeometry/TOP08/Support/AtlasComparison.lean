import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Smooth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry SmoothManifolds
open JointTopology.HandleData

namespace Specs.IndexGeometry.TOP08.Atlas

def boundary : Prop := ∀ M : Space, M.model.boundary M = JointTopology.boundary M.presentation

def invariants : Prop := ∀ (M N : Space) (f : M → N), Smooth M N f → ∀ x,
  MapClassData.rankAt M.presentation N.presentation f x =
    Module.finrank ℝ (LinearMap.range (mfderiv M.model N.model f x).toLinearMap) ∧
  (MapClassData.IsImmersionAt M.presentation N.presentation f x ↔
    Function.Injective (mfderiv M.model N.model f x)) ∧
  (MapClassData.IsSubmersionAt M.presentation N.presentation f x ↔
    Function.Surjective (mfderiv M.model N.model f x))

def embeddings : Prop := ∀ (M N : Space) (f : M → N),
  Embedding M N f ↔ JointTopology.IsSmoothEmbedding M.presentation N.presentation f

def collars : Prop := ∀ (B M : Space) (i : BoundaryMarking B M) (c : CollarChart i),
  let j := fun p : B × Set.Ico (0 : ℝ) c.width => c.enter (p.1, p.2.val)
  (∀ x, j (x, ⟨0, le_rfl, c.positive⟩) = i.incl x) ∧
  (∀ p, j p ∈ JointTopology.boundary M.presentation ↔ p.2.val = 0) ∧
  openProduct (pair (charts B.presentation) (ambient Subtype.val)) (charts M.presentation) j

def orientations : Prop := ∀ (M : Space) (o : _root_.IndexGeometry.GEO12.Orientation M),
  ∃ q : JointTopology.DetData.SmoothOrientation M.presentation, ∀ x (b : Frame M x),
    o.sign x b = 1 ↔ OrientationData.IsPositive (q.val x)
      (exteriorPower.ιMulti ℝ M.dim (fun i => _root_.IndexGeometry.GEO12.Atlas.tangentEquiv M x (b i)))

end Specs.IndexGeometry.TOP08.Atlas
