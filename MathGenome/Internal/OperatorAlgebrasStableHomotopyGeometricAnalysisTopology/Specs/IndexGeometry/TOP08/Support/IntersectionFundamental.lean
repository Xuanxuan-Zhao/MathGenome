import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

noncomputable section
namespace IndexGeometry.TOP08.IntersectionFundamentalSpec
open IntersectionSpec GEO12 Geometry P202Specs.LocalOrientation
open P202Specs.RelativeSingularChains JointTopology.Homotopy.HCover.Spec
open JointTopology.DiskSpec

def interiorOrientation : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M),
    ∃ (A : Manifold M.dim (interiorLift b)) (s : P202Specs.LocalOrientation.Orientation ℤ A),
      ∀ (x : interiorLift b) (c : Cn (Total b) M.dim),
        localFund o c x.val ↔ Represents ℤ (localPair (Total b) x.val) c
          ((relativeHomologyFunctor ℤ ℤ M.dim).map (openLocalInclusion _ x) (s.val x))

def compactClass : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
    (K : Set (Total b)), IsCompact K → K ⊆ interiorLift b →
    ∃! u : SupportedGroup ℤ (Total b) K M.dim,
      ∃ c : Cn (Total b) M.dim, Represents ℤ (supportedPair (Total b) K) c u ∧
        ∀ x ∈ K, localFund o c x

end IndexGeometry.TOP08.IntersectionFundamentalSpec
