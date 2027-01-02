import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GoodCover
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace

open IndexGeometry.TOP05 IndexGeometry.TOP05.Thom Geo0702.Spin.Nerve
open JointGeometry.Spectra.Specs ContinuousMap
namespace IndexGeometry.GEO12.BundlePairsSpec

variable {K X Y : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]

def comparison (V : PlaneBundle K X) (g : V.Metric) (f : C(Y,X)) : Prop :=
  let W := V.pullback f
  let h := pullbackMetric V g f
  let d := diskMap W h V g (pullbackTotal V f) (fun _ => rfl)
  let q := pullbackMap V g f
  Set.MapsTo d (boundary W h) (boundary V g) ∧
  ∃ (r : C(Disk V g, Disk W h)) (s : BasedMap (space V g) (space W h)),
    Set.MapsTo r (boundary V g) (boundary W h) ∧
    (∀ p, s (Thom.mk V g p) = Thom.mk W h (r p)) ∧
    HomotopicWith (d.comp r) (ContinuousMap.id _) (fun u => Set.MapsTo u (boundary V g) (boundary V g)) ∧
    HomotopicWith (r.comp d) (ContinuousMap.id _) (fun u => Set.MapsTo u (boundary W h) (boundary W h)) ∧
    HomotopicRel (q.hom.comp s.hom) (ContinuousMap.id _) {(space V g).point} ∧
    HomotopicRel (s.hom.comp q.hom) (ContinuousMap.id _) {(space W h).point}

def transfer : Prop :=
  ∀ {K X Y : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (V : PlaneBundle K X) (g : V.Metric) (e : HomotopyEquiv X Y),
    comparison V g e.invFun

def finiteModel : Prop :=
  ∀ (M : Manifold), Closed M →
    ∃ (ι : Type) (U : OpenCover M ι),
      Specs.IndexGeometry.GEO12.GoodCover.Model M U ∧
      ∀ (e : HomotopyEquiv M (nerve U.sets).Realization)
        {K : Type} [RCLike K] (V : PlaneBundle K M) (g : V.Metric),
        comparison V g e.invFun

end IndexGeometry.GEO12.BundlePairsSpec
