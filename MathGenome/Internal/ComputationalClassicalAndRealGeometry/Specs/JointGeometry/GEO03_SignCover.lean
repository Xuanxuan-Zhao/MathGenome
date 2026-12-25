import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RoundModel
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CoveringMetricCompleteness

set_option autoImplicit false

noncomputable section

namespace JointGeometry.SignCoverSpecs

open Set Filter
open scoped Topology
open JointGeometry.SpaceFormSpecs JointGeometry.RoundModelSpecs
open SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData
open P202.SpaceFormData (EuclideanModel SphericalModel)
open P202.MetricData P202.CoveringMetricData
open SmoothManifolds.BundleOperationsData (TangentIndex)

/-- The two hemispheres perpendicular to a coordinate axis. -/
def hemisphere {n : ℕ} (i : Fin (n + 1)) (positive : Bool) : Set (Sphere n) :=
  {p | if positive then 0 < p.val i else p.val i < 0}

/-- Smooth hemispherical sheets of the projection. Their inverse maps choose
the representative of a class with the prescribed sign of coordinate (i). -/
def IsHemisphereSheet {n : ℕ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n 1 A) (Q : SmoothManifold n .euclidean (SphereSignQuotient n))
    (i : Fin (n + 1)) (b : Bool)
    (e : OpenPartialHomeomorph (Sphere n) (SphereSignQuotient n)) : Prop :=
  e.source = hemisphere i b ∧
  e.target = sphereSignProjection '' hemisphere i true ∧
  EqOn e sphereSignProjection e.source ∧
  ManifoldSmoothOn Q.smoothStructure.val B.manifold.smoothStructure.val e.symm e.target

/-- The section germs on overlaps differ by the identity or the antipode. -/
def SectionsAgreeUpToSign {n : ℕ}
    (e f : OpenPartialHomeomorph (Sphere n) (SphereSignQuotient n)) : Prop :=
  ∀ z ∈ e.target ∩ f.target,
    f.symm =ᶠ[𝓝 z] e.symm ∨
    f.symm =ᶠ[𝓝 z] (fun y => -(e.symm y))

structure IsSignCover {n : ℕ} {A : EuclideanModel (n + 1)}
    (B : SphericalModel n 1 A) (Q : SmoothManifold n .euclidean (SphereSignQuotient n))
    (g : RiemannianMetric Q) : Prop where
  covering : SmoothCovering B.manifold Q sphereSignProjection
  isometry : IsLocalIsometry (sphereMetric B) g sphereSignProjection
  tangent : ∀ p : Sphere n,
    Function.Bijective (differential B.manifold Q sphereSignProjection covering.2.1 p) ∧
    ∀ v w : TangentSpace B.manifold p,
      pairing g (sphereSignProjection p)
        (differential B.manifold Q sphereSignProjection covering.2.1 p v)
        (differential B.manifold Q sphereSignProjection covering.2.1 p w) =
        sphereDot (B.ambientVector p v) (B.ambientVector p w)
  antipode : ∃ h : IsSmoothMap B.manifold B.manifold (fun p => -p),
    IsLocalIsometry (sphereMetric B) (sphereMetric B) (fun p => -p) ∧
    ∀ (p : Sphere n) (v : TangentSpace B.manifold p),
      B.ambientVector (-p) (differential B.manifold B.manifold (fun p => -p) h p v) =
        -(B.ambientVector p v)
  sheets :
    ∃ e : Fin (n + 1) → Bool → OpenPartialHomeomorph (Sphere n) (SphereSignQuotient n),
      (∀ i b, IsHemisphereSheet B Q i b (e i b)) ∧
      (∀ i, Disjoint (e i true).source (e i false).source ∧
        sphereSignProjection ⁻¹' (e i true).target = (e i true).source ∪ (e i false).source ∧
        ∀ z ∈ (e i true).target, (e i false).symm z = -((e i true).symm z)) ∧
      (∀ z : SphereSignQuotient n, ∃ i, z ∈ (e i true).target) ∧
      (∀ i j b c, SectionsAgreeUpToSign (e i b) (e j c)) ∧
      Q.smoothStructure.val = maximalExtension ⊤
        {d | ∃ i b c, c ∈ B.manifold.smoothStructure.val ∧ d = (e i b).symm.trans c} ∧
      ∀ i b (d : TangentIndex Q),
        ∃ hc : (e i b).trans d.val ∈ B.manifold.smoothStructure.val,
          ∀ p ∈ ((e i b).trans d.val).source, ∀ v : Euclidean n,
            differential B.manifold Q sphereSignProjection covering.2.1 p
                (((tangentRealization B.manifold).space.bundle.trivialization
                  ⟨_, hc⟩).symm p v) =
              ((tangentRealization Q).space.bundle.trivialization d).symm
                (sphereSignProjection p) v

namespace Expected

def exists_signCoverType : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n 1 A)
      (Q : SmoothManifold n .euclidean (SphereSignQuotient n)) (g : RiemannianMetric Q),
      IsRound B ∧ IsSignCover B Q g

end Expected
end JointGeometry.SignCoverSpecs
