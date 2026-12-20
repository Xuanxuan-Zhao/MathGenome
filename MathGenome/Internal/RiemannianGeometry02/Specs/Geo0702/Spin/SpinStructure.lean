import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Boundary
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.MarkedLift
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCover
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric

set_option autoImplicit false
noncomputable section

namespace Geo0702.SpinStructureData

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.LieBracketData
open Geo0702.SpinCoverSpec Geo0702.CliffordSpec Geo0702.FrameData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.Frames Specs.Geo0702.Spin.Lifts
open P202.MetricData
open scoped Matrix

universe u

/-- The matrix form of Clifford conjugation, in the ordered standard frame. -/
structure SpinCover (n : ℕ) where
  rank : 2 ≤ n
  identification : SpinActionSpec.SO n ≃* MatrixGroup.SO n
  standardFrame : IsFrameEquiv identification

/-- Universe lifts let the structure groups act on bundles over any base universe. -/
def SpinCover.hom {n : ℕ} (C : SpinCover n) :
    ULift.{u} (SpinGroup n) →* ULift.{u} (MatrixGroup.SO n) where
  toFun s := ⟨frameCover C.rank C.identification s.down⟩
  map_one' := congrArg ULift.up (map_one _)
  map_mul' s t := congrArg ULift.up (map_mul (frameCover C.rank C.identification) s.down t.down)

/-- Smooth group data compatible with the actual Clifford and matrix models. -/
structure SmoothSpinCover {n : ℕ} (C : SpinCover n) where
  specialOrthogonal : MatrixGroup.CayleyGroupAtlas n
    (Matrix.specialOrthogonalGroup (Fin n) ℝ)
  spin : SpinGroupAtlas n (frameCover C.rank C.identification) specialOrthogonal
  manifold : SmoothManifold (MatrixGroup.dim n) .euclidean (ULift.{u} (SpinGroup n))
  group : LieGroupStructure manifold
  down_smooth : IsSmoothMap manifold spin.manifold ULift.down
  up_smooth : IsSmoothMap spin.manifold manifold ULift.up
  cover_smooth : IsSmoothMap spin.manifold specialOrthogonal.manifold
    (frameCover C.rank C.identification)

/-- An oriented Euclidean topological bundle can be presented by its
principal right SO bundle, using the standard representation to recover
the vector bundle. The marking is to this particular principal bundle. -/
abbrev TopologicalSpinStructure {n : ℕ} {M P : Type u}
    [TopologicalSpace M] [TopologicalSpace P] (C : SpinCover n)
    (F : PrincipalBundle (ULift.{u} (MatrixGroup.SO n)) M P)
    (Q : Type u) [TopologicalSpace Q] :=
  {L : MarkedLift C.hom F Q // ∀ p, IsEvenlyCovered L.mark p (Fin 2)}

/-- The target has the actual positive orthonormal tangent frames as its points.
The compatibility maps match the matrix atlas used by the Clifford cover. -/
structure OrientedFrames {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {C : SpinCover n}
    (D : SmoothSpinCover.{u} C) (g : RiemannianMetric S)
    (o : BundleOrientation (tangentRealization S).space.bundle) where
  manifold : SmoothManifold (MatrixGroup.dim n) .euclidean (ULift.{u} (MatrixGroup.SO n))
  group : LieGroupStructure manifold
  frames : FramePrincipal (fun h : ULift.{u} (MatrixGroup.SO n) => (h.down : MatrixGroup.Mat n))
    g (IsPositiveFrame o) manifold group
  down_smooth : IsSmoothMap manifold D.specialOrthogonal.manifold ULift.down
  up_smooth : IsSmoothMap D.specialOrthogonal.manifold manifold ULift.up

/-- The common smooth marked object, also used when the target is restricted
to an open part of the base. -/
abbrev SmoothSpinLift {n m : ℕ} {a : ModelKind} {M P : Type u}
    [TopologicalSpace M] [TopologicalSpace P] {S : SmoothManifold m a M}
    {C : SpinCover n} (D : SmoothSpinCover.{u} C)
    {H : SmoothManifold (MatrixGroup.dim n) .euclidean (ULift.{u} (MatrixGroup.SO n))}
    {K : LieGroupStructure H} (F : SmoothPrincipalBundle S H K P)
    (Q : Type u) [TopologicalSpace Q] :=
  {L : SmoothMarkedLift C.hom F D.manifold D.group Q //
    ∀ p, IsEvenlyCovered L.mark p (Fin 2)}

/-- A spin structure on the given oriented Riemannian manifold. -/
abbrev SpinStructure {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (Q : Type u) [TopologicalSpace Q] :=
  letI := F.frames.topology
  SmoothSpinLift D F.frames.bundle Q

/-- Forget smoothness without changing the principal bundle or its marking. -/
def SmoothSpinLift.toTopological {n m : ℕ} {a : ModelKind} {M P Q : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q]
    {S : SmoothManifold m a M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {H : SmoothManifold (MatrixGroup.dim n) .euclidean (ULift.{u} (MatrixGroup.SO n))}
    {K : LieGroupStructure H} {F : SmoothPrincipalBundle S H K P}
    (L : SmoothSpinLift D F Q) : TopologicalSpinStructure C F.toPrincipalBundle Q :=
  ⟨L.val.toMarkedLift, L.property⟩

end Geo0702.SpinStructureData

namespace Specs.Geo0702.Spin.SpinStructure

open Geo0702.SpinStructureData
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData
open Geo0702.FrameData P202.MetricData

universe u

abbrev SpinCoverType := type_of% SpinCover
abbrev spinCoverValue : SpinCoverType := SpinCover
abbrev CoverHomType := type_of% @SpinCover.hom
abbrev coverHomValue : CoverHomType := @SpinCover.hom
abbrev SmoothSpinCoverType := type_of% @SmoothSpinCover
abbrev smoothSpinCoverValue : SmoothSpinCoverType := @SmoothSpinCover
abbrev OrientedFramesType := type_of% @OrientedFrames
abbrev orientedFramesValue : OrientedFramesType := @OrientedFrames
abbrev TopologicalSpinStructureType := type_of% @TopologicalSpinStructure
abbrev topologicalSpinStructureValue : TopologicalSpinStructureType := @TopologicalSpinStructure
abbrev SmoothSpinLiftType := type_of% @SmoothSpinLift
abbrev smoothSpinLiftValue : SmoothSpinLiftType := @SmoothSpinLift
abbrev SpinStructureType := type_of% @SpinStructure
abbrev spinStructureValue : SpinStructureType := @SpinStructure
abbrev ForgetType := type_of% @SmoothSpinLift.toTopological
abbrev forgetValue : ForgetType := @SmoothSpinLift.toTopological

def smoothCoverExistsType : Prop :=
  ∀ n, 2 ≤ n → ∃ C : SpinCover n,
    Nonempty (SmoothSpinCover.{u} C) ∧ ∀ h, IsEvenlyCovered (C.hom.{u}) h (Fin 2)

def orientedFramesExistType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : SpinCover n} (D : SmoothSpinCover.{u} C)
    (g : RiemannianMetric S) (o : BundleOrientation (tangentRealization S).space.bundle),
    Nonempty (OrientedFrames D g o)

open Set _root_.SmoothManifolds.MapData SmoothManifolds.LieBracketData
open Geo0702.SpinCoverSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Spin.Lifts

/-- Restricting to an open base (in particular the manifold interior) restricts
both original bundles and the original marking on their fiber products. -/
def smoothRestrictionType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M P Q : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q]
    {S : SmoothManifold m a M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {H : SmoothManifold (MatrixGroup.dim n) .euclidean (ULift.{u} (MatrixGroup.SO n))}
    {K : LieGroupStructure H} {F : SmoothPrincipalBundle S H K P}
    (L : SmoothSpinLift D F Q) (U : Set M) {T : SmoothManifold m b U},
    IsSmoothMap T S (Subtype.val : U → M) →
    ∃ (p : SmoothPrincipalPullback F T (Subtype.val : U → M) continuous_subtype_val)
      (q : SmoothPrincipalPullback L.val.bundle T (Subtype.val : U → M)
        continuous_subtype_val)
      (L' : SmoothSpinLift D p.bundle
        (PullbackTotal L.val.bundle.toPrincipalBundle (Subtype.val : U → M))),
      L'.val.bundle = q.bundle ∧
      L'.val.mark = (pullbackLift L.val.toMarkedLift (Subtype.val : U → M)
        continuous_subtype_val).mark

/-- The restriction to the intrinsic interior has the Euclidean model and
keeps the original marking on the two restricted total spaces. -/
def smoothInteriorType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M P Q : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q]
    {S : SmoothManifold m a M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {H : SmoothManifold (MatrixGroup.dim n) .euclidean (ULift.{u} (MatrixGroup.SO n))}
    {K : LieGroupStructure H} {F : SmoothPrincipalBundle S H K P}
    (L : SmoothSpinLift D F Q),
    let U := _root_.SmoothManifolds.manifoldInterior S
    let f : U → M := Subtype.val
    ∃ (T : SmoothManifold m .euclidean U)
      (p : SmoothPrincipalPullback F T f continuous_subtype_val)
      (q : SmoothPrincipalPullback L.val.bundle T f continuous_subtype_val)
      (L' : SmoothSpinLift D p.bundle (PullbackTotal L.val.bundle.toPrincipalBundle f)),
      L'.val.bundle = q.bundle ∧
      L'.val.mark = (pullbackLift L.val.toMarkedLift f continuous_subtype_val).mark

end Specs.Geo0702.Spin.SpinStructure
