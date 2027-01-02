import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.DoubleCover

noncomputable section
open scoped Manifold
open IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry SmoothManifolds.OrientationData
namespace IndexGeometry.TOP08.Surgery.Rounding.BoundarySigns

def IncomingRays : Prop :=
  ∀ (M W : Geometry.Space) (j : M → W) (d : W.dim = M.dim + 1),
    Embedding M W j → (∀ x, j x ∈ W.model.boundary W) →
    ∀ o : GEO12.Orientation M,
    ∃ s : ∀ x, DeterminantRay W.presentation (j x),
      Continuous (fun x => (⟨j x,s x⟩ : SmoothManifolds.OrientationCoverData.Space W.presentation)) ∧
      ∀ (x : M) (b : Frame M x) (v : Tangent W (j x)), Outward W _ v →
        ∃ a : Frame W (j x), a (Fin.cast d.symm 0) = v ∧
          (∀ i : Fin M.dim, a (Fin.cast d.symm i.succ) =
            mfderiv M.model W.model j x (b i)) ∧
          (IsPositive (s x) (exteriorPower.ιMulti ℝ W.dim (fun i => GEO12.Atlas.tangentEquiv W (j x) (a i))) ↔ o.sign x b = -1)

def OutgoingRays : Prop :=
  ∀ (B W : Geometry.Space) (j : B → W) (d : W.dim = B.dim + 1),
    Embedding B W j → (∀ x, j x ∈ W.model.boundary W) →
    ∀ w : GEO12.Orientation W, ∃ n : GEO12.Orientation B, EndSign B W j d n w 1

end IndexGeometry.TOP08.Surgery.Rounding.BoundarySigns
