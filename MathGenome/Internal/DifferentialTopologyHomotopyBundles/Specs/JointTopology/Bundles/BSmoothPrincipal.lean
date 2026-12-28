import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLie
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DSmoothBundle
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles

/-! TOP-06, chapter 5. The Euclidean base model excludes boundary and
the underlying topological manifold supplies T2 and second countability. -/
namespace JointTopology.Bundles.SmoothData
open SmoothManifolds.ModelData
noncomputable section
universe u v w

variable {n m d : ℕ} {M N P Q G : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace G] [Group G]

/-- Both directions of each right-equivariant trivialization are smooth.
The transition gᵢⱼ is the group coordinate in chart i of the unit section in j. -/
abbrev SmoothPrincipalBundle (S : Manifold n .euclidean M)
    (L : Manifold d .euclidean G) (H : LieStructure L) (P : Type u) [TopologicalSpace P] :=
  Specs.Geo0702.Core.Principal.SmoothPrincipalBundle S L H P

variable {S : Manifold n .euclidean M} {T : Manifold m .euclidean N}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  (B : SmoothPrincipalBundle S L H P)

abbrev SmoothPrincipalSection := Specs.Geo0702.Core.Principal.SmoothPrincipalSection B

abbrev SmoothPrincipalIso (C : SmoothPrincipalBundle S L H Q) :=
  Specs.Geo0702.Core.Principal.SmoothPrincipalIso B C

structure SmoothPrincipalMap (C : SmoothPrincipalBundle T L H Q) (f : C(M, N))
    extends PrincipalMap B.toPrincipalBundle C.toPrincipalBundle f where
  smooth_base : IsSmooth S T f
  smooth_total : IsSmooth B.totalManifold C.totalManifold toFun

variable {ι : Type v} {E : M → Type w} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  {r k : ℕ}

abbrev SmoothMetric [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (V : BundleDefs.VectorBundle S r ι E) := BundleDefs.FiberMetric V

variable [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]

/-- Complex rank k on a specified smooth real bundle. In each frame the
operator is the constant linear map (x,y) ↦ (-y,x). -/
abbrev SmoothComplexStructure (V : BundleDefs.VectorBundle S (k + k) ι E) :=
  Geo0702.BundleData.ComplexStructure V

variable {V : BundleDefs.VectorBundle S (k + k) ι E}

abbrev SmoothHermitianMetric (J : SmoothComplexStructure V) :=
  Geo0702.BundleData.HermitianMetric J

abbrev mulISection (J : SmoothComplexStructure V) :=
  Geo0702.BundleData.ComplexStructure.mulISection J

end
end JointTopology.Bundles.SmoothData

namespace JointTopology.Bundles.SmoothExpected
open JointTopology.Bundles.SmoothData
noncomputable section
abbrev SmoothPrincipalBundleType := type_of% @SmoothData.SmoothPrincipalBundle
abbrev SmoothPrincipalBundleValue : SmoothPrincipalBundleType := @SmoothData.SmoothPrincipalBundle
abbrev SmoothPrincipalSectionType := type_of% @SmoothData.SmoothPrincipalSection
abbrev SmoothPrincipalSectionValue : SmoothPrincipalSectionType := @SmoothData.SmoothPrincipalSection
abbrev SmoothPrincipalIsoType := type_of% @SmoothData.SmoothPrincipalIso
abbrev SmoothPrincipalIsoValue : SmoothPrincipalIsoType := @SmoothData.SmoothPrincipalIso
abbrev SmoothPrincipalMapType := type_of% @SmoothData.SmoothPrincipalMap
abbrev SmoothPrincipalMapValue : SmoothPrincipalMapType := @SmoothData.SmoothPrincipalMap
abbrev SmoothMetricType := type_of% @SmoothData.SmoothMetric
abbrev SmoothMetricValue : SmoothMetricType := @SmoothData.SmoothMetric
abbrev SmoothComplexStructureType := type_of% @SmoothData.SmoothComplexStructure
abbrev SmoothComplexStructureValue : SmoothComplexStructureType := @SmoothData.SmoothComplexStructure
abbrev SmoothHermitianMetricType := type_of% @SmoothData.SmoothHermitianMetric
abbrev SmoothHermitianMetricValue : SmoothHermitianMetricType := @SmoothData.SmoothHermitianMetric
abbrev mulISectionType := type_of% @SmoothData.mulISection
abbrev mulISectionValue : mulISectionType := @SmoothData.mulISection
def complexTransitionsType.{u,v,w} : Prop := Specs.Geo0702.Core.Bundles.ComplexTransitionsType.{u,v,w}
end
end JointTopology.Bundles.SmoothExpected
