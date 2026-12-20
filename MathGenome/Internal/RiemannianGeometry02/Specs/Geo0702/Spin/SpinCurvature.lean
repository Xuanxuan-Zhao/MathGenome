import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinConnection
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCurvature

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Spin.SpinCurvature

open Set
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec Geo0702.Spin.InfinitesimalSpec Geo0702.SpinCoverSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Core.BundleCurvature
open Specs.Geo0702.Holonomy.Induced Specs.Geo0702.Holonomy.PrincipalDifferential
open Specs.Geo0702.Spin.SpinConnection

universe u

section
variable {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q)

variable {R : Representation ℂ (ULift.{u} (SpinGroup n)) (SpinFiberModel.{u} m)}
    {e : SpinFiberModel.{u} m ≃L[ℝ] Euclidean (2 ^ m + 2 ^ m)}
    (A : letI := F.frames.topology; SmoothRealization P.val.bundle.toPrincipalBundle R S e)

/-- Curvature in the frame marked by any smooth local spin section.
The matrix entry pairs the image of the input axis with the output axis. -/
def CliffordCurvature (K : Tensor (tangentBundle S))
    (Kspin : letI := A.topology; letI := A.addCommGroup; letI := A.module; Tensor A.bundle) : Prop :=
  letI := F.frames.topology
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  ∀ (U : Set M) (hU : IsOpen U) (σ : U → Q)
    (_ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
    (hπ : ∀ x : U, P.val.bundle.proj (σ x) = x.val)
    (p : U) (X Y : TangentSpace S p.val) (ψ : SpinFiberModel.{u} m),
    let frame := markedFrame F P (σ p) (hπ p)
    Kspin.val p.val X Y (hπ p ▸ representative A (σ p) ψ) =
      (hπ p ▸ representative A (σ p) ⟨(1 / 4 : ℝ) •
        ∑ a : Fin n, ∑ b : Fin n,
          g.form p.val (K.val p.val X Y (frame (axis n a))) (frame (axis n b)) •
            cOp n m (axis n a) (cOp n m (axis n b) ψ.down)⟩)

/-- D03.06 for the induced connection with the lifted-frame expression
of D03.05. The two tensors represent the respective curvature commutators. -/
def SpinCurvature : Prop :=
  letI := F.frames.topology
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  (n = 2 * m ∨ n = 2 * m + 1) →
  ∀ (nabla : Connection (tangentBundle S)), IsLeviCivita g nabla →
  ∀ (ω : PrincipalConnection P.val.bundle)
    (ρ : SmoothAlgebraRepresentation D.manifold (Module.End ℝ (SpinFiberModel.{u} m))),
    Specs.Geo0702.Holonomy.Induced.Represents R ρ →
  ∀ (nablaS : Connection A.bundle), LocalExpression A ω ρ nablaS →
    (∀ (U : Set M) (hU : IsOpen U) (σ : U → Q)
      (hσ : IsSmoothMap (openManifold S U hU) P.val.bundle.totalManifold σ)
      (hπ : ∀ x : U, P.val.bundle.proj (σ x) = x.val)
      (p : U) (w : TangentSpace (openManifold S U hU) p) (ψ : SpinFiberModel.{u} m),
      let hι := (_root_.SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.2
      (coefficient ω ρ σ hσ p w ψ).down =
        bivector n m (tangentCoefficient F P nabla σ hπ p
          (differential _ S Subtype.val hι p w)) ψ.down) →
  ∀ (K : Tensor (tangentBundle S)) (Kspin : Tensor A.bundle),
    Specs.Geo0702.Core.BundleCurvature.Represents nabla K → Specs.Geo0702.Core.BundleCurvature.Represents nablaS Kspin →
    CliffordCurvature F P A K Kspin

/-- The Levi-Civita and associated spin connections admit the tensors in
D03.06. The spin connection is induced by the marked lift of the frame
connection, on the bundle of the exterior Clifford representation. -/
def ExistsSpinCurvature : Prop :=
  letI := F.frames.topology
  (n = 2 * m ∨ n = 2 * m + 1) →
  ∀ (nabla : Connection (tangentBundle S)), IsLeviCivita g nabla →
  ∃ (π : Cl n →ₐ[ℝ] Geo0702.Spin.SpinModuleSpec.End m),
    (∀ v, π (ι n v) = Geo0702.Spin.SpinModuleSpec.action n m v) ∧
  ∃ (R : Representation ℂ (ULift.{u} (SpinGroup n)) (SpinFiberModel.{u} m)),
    (∀ s ψ, (R.linear s ψ).down = π (spinVal s.down) ψ.down) ∧
  ∃ (e : SpinFiberModel.{u} m ≃L[ℝ] Euclidean (2 ^ m + 2 ^ m))
    (A : SmoothRealization P.val.bundle.toPrincipalBundle R S e)
    (ρ : SmoothAlgebraRepresentation D.manifold (Module.End ℝ (SpinFiberModel.{u} m))),
    Specs.Geo0702.Holonomy.Induced.Represents R ρ ∧
  ∃ (α : Specs.Geo0702.Holonomy.Horizontal.FrameConnection F.frames nabla)
    (ω : PrincipalConnection P.val.bundle),
    Specs.Geo0702.Spin.LiftConnection.ProjectsForm P.val ω.form α.connection.form ∧
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  ∃ (nablaS : Connection A.bundle), LocalExpression A ω ρ nablaS ∧
  ∃ (K : Tensor (tangentBundle S)) (Kspin : Tensor A.bundle),
    Specs.Geo0702.Core.BundleCurvature.Represents nabla K ∧ Specs.Geo0702.Core.BundleCurvature.Represents nablaS Kspin ∧
    CliffordCurvature F P A K Kspin

end

def SpinCurvatureType : Prop :=
  ∀ {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q),
    letI := F.frames.topology
    ∀ {R : Representation ℂ (ULift.{u} (SpinGroup n)) (SpinFiberModel.{u} m)}
      {e : SpinFiberModel.{u} m ≃L[ℝ] Euclidean (2 ^ m + 2 ^ m)}
      (A : SmoothRealization P.val.bundle.toPrincipalBundle R S e),
      SpinCurvature F P A

def ExistsSpinCurvatureType : Prop :=
  ∀ {n m : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q), ExistsSpinCurvature (m := m) F P

end Specs.Geo0702.Spin.SpinCurvature
