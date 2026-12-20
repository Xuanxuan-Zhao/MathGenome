import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SplitClasses
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DoubleObstruction
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinCover

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Spin.SplitObstruction

open Bundle Geo0702.FrameData
open Geo0702.DoubleObstruction.Spec
open Geo0702.SpinCoverSpec
open Geo0702.CliffordSpec (SpinGroup)
open Specs.Geo0702.Core.Frames (FramePrincipal)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.SplitClasses (LineSplitting)
open Specs.Geo0702.Spin.ProjectiveFormula (F₂)
open Specs.Geo0702.Spin.StiefelWhitney (w)
open Specs.Geo0702.Spin.Lines (FramePrincipalType FramePrincipalFormula liftTransitions)
open Specs.Geo0702.Spin.OrientationClass (w1)
open _root_.SmoothManifolds (ModelKind)
open TopologicalSpace
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open P202Specs.SmallChainHomology (OpenCover)
open P202Specs.CupProduct (NaturalCohomologyRing)
open Geo0702.Augmentation.Spec (GoodCover)

universe u v s

/-- The spin covering written in frame matrix coordinates, with the groups
lifted to the universe of the base and the frame bundle. -/
def liftedSpinCover {r : ℕ} (hr : 2 ≤ r)
    (e : Geo0702.SpinActionSpec.SO r ≃* MatrixGroup.SO r) :
    ULift.{u} (SpinGroup r) →* ULift.{u} (MatrixGroup.SO r) :=
  MulEquiv.ulift.symm.toMonoidHom.comp ((frameCover hr e).comp MulEquiv.ulift.toMonoidHom)

/-- On the actual oriented orthonormal frame bundle of an orthogonal sum
of real metric lines, the spin obstruction is the ordered sum of the
pairwise cups of the line classes and is the second Stiefel–Whitney class. -/
def SplitSpinObstruction : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {n m : ℕ} {a : ModelKind} {M : SmoothManifold n a Y}
    {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    {V : SmoothVectorBundle M (m + 1) ι E} (g : SmoothFiberMetric V)
    (B : MetricBundle.UnderlyingMetricBundle V g)
    {κ : Type s} (S : LineSplitting B.val κ)
    (D : ∀ i, FramePrincipalType (liftTransitions (S.line i))),
    (∀ i, FramePrincipalFormula (liftTransitions (S.line i)) (D i)) →
    ∀ (o : BundleOrientation V)
      {L : SmoothManifold (MatrixGroup.dim (m + 1)) .euclidean
        (ULift.{u} (MatrixGroup.SO (m + 1)))} {H : LieGroupStructure L}
      (F : FramePrincipal (fun h : ULift.{u} (MatrixGroup.SO (m + 1)) =>
        (h.down : MatrixGroup.Mat (m + 1))) g (IsPositiveFrame o) L H)
      (hr : 2 ≤ m + 1) (e : Geo0702.SpinActionSpec.SO (m + 1) ≃* MatrixGroup.SO (m + 1)),
    IsFrameEquiv e →
    ∀ (q : CentralDoubleCover (liftedSpinCover.{u} hr e))
      {α : Type u} [LinearOrder α] (U : OpenCover (TopCat.of Y) α), GoodCover U →
    ∀ (μ : NaturalCohomologyRing.{0,u} F₂) (c : SingularClass Y),
      letI := F.topology
      IsObstruction q F.bundle.toPrincipalBundle U c →
      c = (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (μ.ring (TopCat.of Y)).product 1 1 (w1 (D i)) (w1 (D j))) ∧
      c = w B.val 2 (by decide) hr

end Specs.Geo0702.Spin.SplitObstruction
