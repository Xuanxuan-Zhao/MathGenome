import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinStructure
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Horizontal

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Spin.LiftConnection

open Set
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.LieBracketData
open Geo0702.SpinStructureData Geo0702.FrameData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Holonomy.Horizontal
open Specs.Geo0702.Spin.Lifts
open P202.MetricData P202.ConnectionData P202.LeviCivitaData

universe u

section Marked

variable {G H M P Q : Type u} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M]
  [TopologicalSpace P] [TopologicalSpace Q]
  {n d r : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
  {LG : SmoothManifold d .euclidean G} {LH : SmoothManifold r .euclidean H}
  {GG : LieGroupStructure LG} {HH : LieGroupStructure LH}
  {κ : G →* H} {B : SmoothPrincipalBundle S LH HH P}

def lieDifferentialValue (hκ : IsSmoothMap LG LH κ) :
    PrincipalLieAlgebra LG →ₗ[ℝ] PrincipalLieAlgebra LH :=
  Eq.mp (congrArg (fun y => PrincipalLieAlgebra LG →ₗ[ℝ] TangentSpace LH y)
    (map_one κ)) (differential LG LH κ hκ 1)

abbrev lieDifferentialType := type_of% @lieDifferentialValue

/-- Coordinate-independent evaluation of the marking pullback in any degree. -/
def ProjectsForm (L : SmoothMarkedLift κ B LG GG Q) {k : ℕ}
    (α : PrincipalForm L.bundle k) (β : PrincipalForm B k) : Prop :=
  ∀ p v, lieDifferentialValue L.smooth_hom (principalFormEval L.bundle α p v) =
    principalFormEval B β (L.mark p)
      (fun i => differential L.bundle.totalManifold B.totalManifold L.mark L.smooth_mark p (v i))

end Marked

/-- Lift the Levi–Civita connection on the particular oriented frame bundle
in the marking. The section and frame in the last clause describe the same
frame, as expressed by their identity change-of-basis matrix. -/
def LeviCivitaLift : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n a M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (L : SpinStructure F Q)
    (nabla : Connection (tangentBundle S)), IsLeviCivita g nabla →
    letI := F.frames.topology
    ∃ (A : FrameConnection F.frames nabla)
      (ω : PrincipalConnection L.val.bundle)
      (dq : PrincipalLieAlgebra D.manifold ≃ₗ[ℝ] PrincipalLieAlgebra F.manifold),
      dq.toLinearMap = lieDifferentialValue L.val.smooth_hom ∧
      (∀ v w, dq (principalLieBracket D.group v w) =
        principalLieBracket F.group (dq v) (dq w)) ∧
      ProjectsForm L.val ω.form A.connection.form ∧
      ProjectsForm L.val (principalCurvature L.val.bundle ω)
        (principalCurvature F.frames.bundle A.connection) ∧
      (∀ p, IsCompl (horizontalSpace L.val.bundle ω p)
        (LinearMap.ker (differential L.val.bundle.totalManifold S L.val.bundle.proj
          L.val.bundle.smooth_proj p))) ∧
      (∀ p h v, v ∈ horizontalSpace L.val.bundle ω p →
        principalRightDifferential L.val.bundle h p v ∈
          horizontalSpace L.val.bundle ω (L.val.bundle.action.act p h)) ∧
      ∀ {U : Set M} {hU : IsOpen U}
        (e : LocalFrame (tangentBundle S) U hU)
        (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
          if i = j then 1 else 0)
        (s : U → Q) (hs : IsSmoothMap (openManifold S U hU) L.val.bundle.totalManifold s)
        (hp : ∀ x, F.frames.bundle.proj (L.val.mark (s x)) = x.val)
        (hse : ∀ x, frameCoordinates F.frames e
          ⟨L.val.mark (s x), by
            change F.frames.bundle.proj (L.val.mark (s x)) ∈ U
            rw [hp x]
            exact x.property⟩ = 1)
        (x : U) (v : TangentSpace (openManifold S U hU) x) (i j : Fin n),
        ((A.lieMatrix (dq (principalOneForm L.val.bundle ω.form (s x)
          (differential (openManifold S U hU) L.val.bundle.totalManifold s hs x v)))) :
            Matrix (Fin n) (Fin n) ℝ) i j =
          g.form x.val (pointDerivative nabla
            (_root_.SmoothManifolds.SectionExtension.totalSection (e.section_ j)) x.val
            (differential (openManifold S U hU) S Subtype.val
              (by
                exact (Classical.choose_spec (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU)).2.2) x v))
            (e.basis x i)

end Specs.Geo0702.Spin.LiftConnection
