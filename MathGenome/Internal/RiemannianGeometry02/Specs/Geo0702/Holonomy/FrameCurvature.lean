import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Horizontal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCurvature

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.FrameCurvature

open Bundle
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open _root_.SmoothManifolds.MapData
open P202.ConnectionData P202.TorsionMetricData
open Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat dim O SO)
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents FrameFormula)
open Specs.Geo0702.Holonomy.Horizontal

universe u v

section Frame

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  {F : FramePrincipal A g carrier L H} {C : Connection B}

local notation "P" => {p : FrameTotal g // carrier p}

/-- Curvature evaluated in order on the two total-space vectors, in the
matrix representation of the identity tangent Lie algebra. -/
def curvatureMatrix (ω : FrameConnection F C) (p : P) :
    letI := F.topology
    TangentSpace F.bundle.totalManifold p → TangentSpace F.bundle.totalManifold p → Mat r :=
  letI := F.topology
  fun v w => (ω.lieMatrix
    (principalFormEval F.bundle (principalCurvature F.bundle ω.connection) p ![v, w]) : Mat r)

/-- Projection onto the vertical summand of the connection splitting. -/
def verticalPart (ω : FrameConnection F C) (p : P) :
    letI := F.topology
    TangentSpace F.bundle.totalManifold p →ₗ[ℝ] TangentSpace F.bundle.totalManifold p :=
  letI := F.topology
  (principalFundamental F.bundle p).comp (principalOneForm F.bundle ω.connection.form p)

/-- The curvature matrix has output index first. This tests the actual
endomorphism on each frame column, using the original fiber metric. -/
def HorizontalCurvature (ω : FrameConnection F C) (R : Tensor B) : Prop :=
  letI := F.topology
  ∀ (p : P) (x y : TangentSpace S (F.bundle.proj p)) (i j : Fin r),
    curvatureMatrix ω p (ω.horizontalLift p x).val (ω.horizontalLift p y).val i j =
      g.form (F.bundle.proj p)
        (R.val (F.bundle.proj p) x y (frameColumn F p j)) (frameColumn F p i)

/-- On horizontal lifts, the bracket's vertical projection has the
negative curvature as its fundamental Lie algebra coefficient. -/
def VerticalBracket (ω : FrameConnection F C) : Prop :=
  letI := F.topology
  ∀ (X Y : Field S) (Xh Yh : Field F.bundle.totalManifold),
    (∀ p, Xh.val p = (ω.horizontalLift p (X.val (F.bundle.proj p))).val) →
    (∀ p, Yh.val p = (ω.horizontalLift p (Y.val (F.bundle.proj p))).val) →
    ∀ p, verticalPart ω p ((bracket Xh Yh).val p) =
      principalFundamental F.bundle p
        (-(principalFormEval F.bundle (principalCurvature F.bundle ω.connection)
          p ![Xh.val p, Yh.val p]))

/-- A smooth frame-group matrix representation is part of the orthogonal
and special orthogonal realizations. The identities are independent of a
choice of local orthonormal frame and apply on either realization. -/
def Comparison (ω : FrameConnection F C) (R : Tensor B) : Prop :=
  (∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h) →
    Represents C R → HorizontalCurvature ω R ∧ VerticalBracket ω ∧ FrameFormula C R

def comparisonType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
    {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
    {A : G → Mat r} {carrier : FrameTotal g → Prop}
    {F : FramePrincipal A g carrier L H} {C : Connection B}
    (ω : FrameConnection F C) (R : Tensor B), Comparison ω R

end Frame

/-- Compatible orthogonal and positive-frame realizations for every metric
connection. The curvature identities use the same connections as the
restriction of the connection form along the positive-frame inclusion. -/
def existsType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B),
    Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form →
    ∀ (R : Tensor B), Represents C R →
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g (fun _ => True) L H)
      (ω : FrameConnection F C),
      HorizontalCurvature ω R ∧ VerticalBracket ω ∧
      ∀ o : BundleOrientation B,
        ∃ (L₀ : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r)))
          (H₀ : LieGroupStructure L₀)
          (F₀ : FramePrincipal (fun h : ULift.{u} (SO r) => (h.down : Mat r))
            g (IsPositiveFrame o) L₀ H₀)
          (ω₀ : FrameConnection F₀ C),
          HorizontalCurvature ω₀ R ∧ VerticalBracket ω₀ ∧
          letI := F.topology
          letI := F₀.topology
          ∃ (hi : IsSmoothMap F₀.bundle.totalManifold F.bundle.totalManifold
            (fun p => ⟨p.val, trivial⟩)),
          ∀ p v, (ω₀.lieMatrix (principalOneForm F₀.bundle ω₀.connection.form p v) : Mat r) =
            (ω.lieMatrix (principalOneForm F.bundle ω.connection.form ⟨p.val, trivial⟩
              (_root_.SmoothManifolds.differential F₀.bundle.totalManifold F.bundle.totalManifold
                (fun q => ⟨q.val, trivial⟩) hi p v)) : Mat r)

abbrev curvatureMatrixType := type_of% @curvatureMatrix
abbrev verticalPartType := type_of% @verticalPart

end Specs.Geo0702.Holonomy.FrameCurvature
