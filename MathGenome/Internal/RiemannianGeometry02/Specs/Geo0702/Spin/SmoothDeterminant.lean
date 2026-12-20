import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CWClassification
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmoothCoverLift

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace Specs.Geo0702.Spin.SmoothDeterminant

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.MapData
open _root_.P202.MetricData _root_.P202.ConnectionData
open _root_.Geo0702.SpinStructureData (SpinCover)
open _root_.Geo0702.Bockstein.Spec (rho₂)
open _root_.Geo0702.CircleBundles.Spec (LineClasses IsClassification ofLine)
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Spin.CoverLift Specs.Geo0702.Spin.FrameTransport
open Specs.Geo0702.Spin.SpinCLift Specs.Geo0702.Spin.Lines
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.TopologicalCriteria (H2 frameIdentification)

universe u

/-- With the same total space, the two descriptions of the determinant marking
are equivalent in the smooth category. -/
def MarkingEquivalence : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {Y P Q J : Type u}
    [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {S : SmoothManifold m a Y}
    {LG : SmoothManifold (_root_.Geo0702.SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)}
    {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim n) .euclidean
      (FrameGroup.{u} n)}
    {LU : SmoothManifold 1 .euclidean UnitGroup.{u}}
    {GG : LieGroupStructure LG} {HH : LieGroupStructure LH} {UU : LieGroupStructure LU}
    (hn : 2 ≤ n) (e : FrameIdentification n) (B : SmoothPrincipalBundle S LH HH P)
    (L : SmoothHermitianLine S J) (U : SmoothUnitFrameBundle L LU UU)
    (product : JointTargetBundleType.{u}),
    LU.smoothStructure.val = maximalExtension (⊤ : ℕ∞) circleFrameAtlas →
    IsSmoothMap LG LU (determinantCharacter n) →
    (Nonempty (SmoothJointStructure (Q := Q) product hn e B LG GG U) ↔
      Nonempty (SmoothPrescribedDeterminant (Q := Q) hn e B LG GG L))

/-- The joint homomorphism in the Lie atlases used for the two factors and
their product. -/
structure JointCoverAtlas {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim n) .euclidean
      (FrameGroup.{u} n))
    (LG : SmoothManifold (_root_.Geo0702.SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)) where
  unitManifold : SmoothManifold 1 .euclidean UnitGroup.{u}
  unitGroup : LieGroupStructure unitManifold
  unitAtlas : unitManifold.smoothStructure.val =
    maximalExtension (⊤ : ℕ∞) circleFrameAtlas
  product : PrincipalProduct (c := .euclidean) LH unitManifold
  productGroup : LieGroupStructure product.manifold
  smooth : IsSmoothMap LG product.manifold (jointProjection hn e)
  localInverse : SmoothLocalInverse LG product.manifold (jointProjection hn e)

/-- The prescribed-line criterion on the actual oriented orthonormal tangent
frames. The Chern class map is normalized by the positive Thom class. -/
def Criterion : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S),
    letI := (tangentRealization S).space.topology
    ∀ (o : TangentOrientation S)
      (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
      {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim (m + 1))
        .euclidean (FrameGroup.{u} (m + 1))}
      {HH : LieGroupStructure LH} (F : OrientedFrameBundle g o LH HH)
      (C : SpinCover (m + 1))
      {LG : SmoothManifold (_root_.Geo0702.SpinCSpec.Dim (m + 1)) .euclidean
        (SpinCGroup.{u} (m + 1))}
      (GG : LieGroupStructure LG)
      (_ : JointCoverAtlas C.rank (frameIdentification C) LH LG)
      {J : Type u} (L : SmoothHermitianLine S J)
      (c : LineClasses M → H2 M), IsClassification.{u,u} (X := TopCat.of M) c →
    letI := F.topology
    (∃ (Q : Type u) (t : TopologicalSpace Q),
      letI := t
      Nonempty (SmoothPrescribedDeterminant (Q := Q) C.rank (frameIdentification C)
        F.bundle LG GG L)) ↔
      rho₂ (TopCat.of M) (c (ofLine L.toUnitTransitions)) = w B.val 2 (by decide) C.rank

/-- The Cayley and standard circle group atlases admit the smooth joint
cover by the Spin-c group in the common intrinsic manifold interface. -/
def CanonicalAtlas : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (e : FrameIdentification n)
    (K : Specs.Geo0702.Core.OrthogonalGroup.CayleyGroupAtlas n
      (Matrix.specialOrthogonalGroup (Fin n) ℝ))
    (LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim n) .euclidean
      (FrameGroup.{u} n)),
    IsSmoothMap LH K.manifold ULift.down →
    IsSmoothMap K.manifold LH ULift.up →
    ∃ (LG : SmoothManifold (_root_.Geo0702.SpinCSpec.Dim n) .euclidean (SpinCGroup.{u} n)),
      Nonempty (LieGroupStructure LG × JointCoverAtlas hn e LH LG)

/-- Existence with the specified determinant for the oriented orthonormal
frames with their lifted Cayley group atlas. The Spin-c atlas and principal
bundle are constructed. -/
def CanonicalCriterion : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S),
    letI := (tangentRealization S).space.topology
    ∀ (o : TangentOrientation S)
      (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
      {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim (m + 1)) .euclidean
        (FrameGroup.{u} (m + 1))}
      {HH : LieGroupStructure LH} (F : OrientedFrameBundle g o LH HH)
      (C : SpinCover (m + 1))
      (K : Specs.Geo0702.Core.OrthogonalGroup.CayleyGroupAtlas (m + 1)
        (Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ)),
      IsSmoothMap LH K.manifold ULift.down →
      IsSmoothMap K.manifold LH ULift.up →
      ∀ {J : Type u} (L : SmoothHermitianLine S J)
        (c : LineClasses M → H2 M), IsClassification.{u,u} (X := TopCat.of M) c →
    letI := F.topology
    (∃ (LG : SmoothManifold (_root_.Geo0702.SpinCSpec.Dim (m + 1)) .euclidean
        (SpinCGroup.{u} (m + 1)))
      (GG : LieGroupStructure LG) (_ : JointCoverAtlas C.rank (frameIdentification C) LH LG)
      (Q : Type u) (t : TopologicalSpace Q),
      letI := t
      Nonempty (SmoothPrescribedDeterminant (Q := Q) C.rank (frameIdentification C)
        F.bundle LG GG L)) ↔
      rho₂ (TopCat.of M) (c (ofLine L.toUnitTransitions)) = w B.val 2 (by decide) C.rank

/-- Reduction of the Thom-normalized Chern class of every determinant
of a smooth Spin-c lift of the oriented orthonormal tangent frames. -/
def ExistingDeterminant : Prop :=
    ∀ {m : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (m + 1) .euclidean M) (g : RiemannianMetric S)
    (o : TangentOrientation S)
    (B : MetricBundle.UnderlyingMetricBundle (tangentBundle S) g)
    {LH : SmoothManifold (Specs.Geo0702.Core.OrthogonalGroup.dim (m + 1)) .euclidean
      (FrameGroup.{u} (m + 1))}
    {HH : LieGroupStructure LH} (F : OrientedFrameBundle g o LH HH)
    (C : SpinCover (m + 1)) {Q : Type u} [TopologicalSpace Q]
    {LG : SmoothManifold (_root_.Geo0702.SpinCSpec.Dim (m + 1)) .euclidean (SpinCGroup.{u} (m + 1))}
    {GG : LieGroupStructure LG}
    (c : LineClasses M → H2 M) (_ : IsClassification.{u,u} (X := TopCat.of M) c),
    letI := F.topology
    ∀ (D : SmoothStructure C.rank (frameIdentification C) F.bundle LG GG Q)
      (L : SmoothHermitianLine S (↥D.bundle.charts)),
      DeterminantPresentation D.bundle.toPrincipalBundle L.toUnitTransitions →
      rho₂ (TopCat.of M) (c (ofLine L.toUnitTransitions)) = w B.val 2 (by decide) C.rank

end Specs.Geo0702.Spin.SmoothDeterminant
