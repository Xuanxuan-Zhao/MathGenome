import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.FrameConnectionForm

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Holonomy.Horizontal

open Set Bundle Matrix
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt)
open P202.ConnectionData
open Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O SO Skew dim)
open Specs.Geo0702.Holonomy.Horizontal

universe u v

theorem connectionMatrixPairing : ConnectionMatrixPairing.{u,v} :=
  FrameConnectionForm.connectionMatrixPairing

section Assembly

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}

/-- Assemble the connection and its lift, retaining the evaluation identity
used to compare the two frame bundles. -/
private theorem exists_frameConnection (F : FramePrincipal A g carrier L H)
    (C : Connection B) (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (hMul : ∀ x y, A (x * y) = A x * A y) (hInv : ∀ h, A h⁻¹ = (A h)ᵀ)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r)
    (hJ : ∀ ξ i j, (J ξ : Mat r) i j = scalarDerivative L (fun h => A h i j) 1 ξ) :
    letI := F.topology
    ∃ ω : FrameConnection F C, ∀ p (w : TangentSpace F.bundle.totalManifold p),
      (ω.lieMatrix (principalOneForm F.bundle ω.connection.form p w) : Mat r) =
        FrameConnectionForm.matrixConnectionForm F C p w := by
  letI := F.topology
  obtain ⟨conn, hEval, hEvalSmooth⟩ :=
    FrameConnectionForm.framePrincipalConnection_exists F C hC hA hMul hInv J hJ
  obtain ⟨proj, hProj, hEquivariant, hSmooth⟩ :=
    PrincipalHorizontalLift.principalHorizontalLift_spec F.bundle conn
  let connWithLift : FrameConnection F C :=
    { connection := conn
      lieMatrix := J
      lieMatrix_apply := hJ
      local_formula := by
        intro U hU e he p w
        exact (hEval p.val w).trans (FrameConnectionForm.matrixConnectionForm_eq_local F C hA e he p w)
      curve_formula := by
        intro c J' t ht hJ' w hw j
        rw [hEval]
        exact FrameConnectionForm.matrixConnectionForm_curve F C hA ht hJ' hw j
      horizontalLift := fun p => (proj p).symm
      horizontalLift_projects := fun p w =>
        (hProj p _).symm.trans ((proj p).apply_symm_apply w)
      horizontalLift_smooth := hSmooth hEvalSmooth
      horizontalLift_equivariant := hEquivariant }
  exact ⟨connWithLift, hEval⟩

end Assembly

theorem frameConnections : FrameConnectionsExist.{u,v} := by
  intro n r a M _ S ι E _ _ _ B g C hC
  let orthogonal := Geo0702.OrthogonalGroup.orthogonalAtlas r
  let specialOrthogonal := Geo0702.OrthogonalGroup.specialOrthogonalAtlas r
  obtain ⟨L, H, F, hd, hu, _, oriented⟩ :=
    Geo0702.Core.Frames.smoothFrameBundles g orthogonal specialOrthogonal
  letI := F.topology
  obtain ⟨J, hJ⟩ := FrameConnectionForm.orthogonalLiftedLieMatrix L hd hu
  obtain ⟨conn, hEval⟩ := exists_frameConnection F C hC
    (FrameConnectionForm.cayleyLiftedMatrix_smoothAt orthogonal hd)
    (fun _ _ => rfl) (fun _ => rfl) J hJ
  refine ⟨L, H, F, conn, ?_⟩
  intro o
  obtain ⟨L₀, H₀, F₀, hd₀, hu₀, hi, _⟩ := oriented o
  letI := F₀.topology
  obtain ⟨J₀, hJ₀⟩ := FrameConnectionForm.specialOrthogonalLiftedLieMatrix L₀ hd₀ hu₀
  obtain ⟨conn₀, hEval₀⟩ := exists_frameConnection F₀ C hC
    (FrameConnectionForm.cayleyLiftedMatrix_smoothAt specialOrthogonal hd₀)
    (fun _ _ => rfl) (fun _ => rfl) J₀ hJ₀
  refine ⟨L₀, H₀, F₀, conn₀, hi, ?_⟩
  intro p w
  rw [hEval₀, hEval]
  exact (FrameConnectionForm.matrixConnectionForm_positiveFrames C o F F₀ hd hd₀ hi p w).symm

theorem leviCivitaFrameConnections : LeviCivitaFrameConnectionsExist.{u} := by
  intro n a M _ S g C hC
  exact frameConnections g C hC.2

end Geo0702.Holonomy.Horizontal
