import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Horizontal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PrincipalHorizontalLift

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.FrameConnectionForm

open Set Bundle Matrix
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.FrameData (VectorSmoothAt totalize)
open P202.ConnectionData P202.CurveConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat dim Skew CayleyGroupAtlas)
open Specs.Geo0702.Holonomy.Horizontal
open scoped Matrix Topology
universe u v

section Frame
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)



def localConnectionMatrix (C : Connection B) {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU) :
    letI := F.topology
    (p : ↥(F.bundle.proj ⁻¹' U)) →
      TangentSpace F.bundle.totalManifold p.val →ₗ[ℝ] Mat r := by
  letI := F.topology
  intro p
  let a := frameCoordinates F e p
  let K : TangentSpace F.bundle.totalManifold p.val →ₗ[ℝ] Mat r :=
    LinearMap.pi (fun i => LinearMap.pi (fun j =>
      (connectionForm C e ⟨F.bundle.proj p.val, p.property⟩ i j).comp
        (projectionDifferential F p.val)))
  let D : TangentSpace F.bundle.totalManifold p.val →ₗ[ℝ] Mat r :=
    LinearMap.pi (fun i => LinearMap.pi (fun j => scalarDerivative F.bundle.totalManifold
      (totalize (fun q => frameCoordinates F e q i j)) p.val))
  exact ((LinearMap.mulLeft ℝ aᵀ).comp ((LinearMap.mulRight ℝ a).comp K)) +
    (LinearMap.mulLeft ℝ aᵀ).comp D

theorem exists_chartFrame :
    letI := F.topology
    ∀ p : {p : FrameTotal g // carrier p}, ∃ (c : PrincipalChart F.bundle.proj F.bundle.action)
      (_ : c ∈ F.bundle.charts) (_ : F.bundle.proj p ∈ c.baseSet)
      (e : LocalFrame B c.baseSet c.isOpen_baseSet),
        ∀ x z, HEq ((PrincipalChart.section c x).val.2.val z) ((e.basis x).equivFun.symm z) := by
  letI := F.topology
  intro p
  obtain ⟨c, hc, hp⟩ := F.bundle.covers (F.bundle.proj p)
  obtain ⟨e, he⟩ := F.local_frames c hc
  exact ⟨c, hc, hp, e, he⟩

def chartAt (p : {p : FrameTotal g // carrier p}) :
    letI := F.topology
    PrincipalChart F.bundle.proj F.bundle.action :=
  (exists_chartFrame F p).choose

def chartAt_frame (p : {p : FrameTotal g // carrier p}) :
    letI := F.topology
    LocalFrame B (chartAt F p).baseSet (chartAt F p).isOpen_baseSet :=
  (exists_chartFrame F p).choose_spec.2.2.choose

/-- The local expressions define a matrix-valued linear form on every full
tangent fiber of the frame bundle. -/
def matrixConnectionFormValue (C : Connection B) (p : {p : FrameTotal g // carrier p}) :
    letI := F.topology
    TangentSpace F.bundle.totalManifold p →ₗ[ℝ] Mat r :=
  localConnectionMatrix F C (chartAt_frame F p)
    ⟨p, (exists_chartFrame F p).choose_spec.2.1⟩



end Frame

def MatrixConnectionFormType :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)
    (C : Connection B) (p : {p : FrameTotal g // carrier p}),
    letI := F.topology
    TangentSpace F.bundle.totalManifold p →ₗ[ℝ] Mat r


def ConnectionMatrixPairingType : Prop := ConnectionMatrixPairing.{u,v}

def CayleyLiftedLieMatrix : Prop :=
  ∀ {r : ℕ} {J : Submonoid (Mat r)} [Group ↥J]
    (C : CayleyGroupAtlas r J)
    (L : SmoothManifold (dim r) .euclidean (ULift.{u} ↥J))
    (hd : IsSmoothMap L C.manifold ULift.down) (hu : IsSmoothMap C.manifold L ULift.up),
    ∃ e : TangentSpace L (ULift.up (1 : ↥J)) ≃ₗ[ℝ] Specs.Geo0702.Core.OrthogonalGroup.Skew r,
      ∀ v i j, (e v : Mat r) i j =
        scalarDerivative L (fun h : ULift.{u} ↥J => h.down.val i j) (ULift.up 1) v

def MatrixConnectionFormSkew : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)
    (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h),
    letI := F.topology
    ∀ (p : {p : FrameTotal g // carrier p}) (v : TangentSpace F.bundle.totalManifold p),
      (matrixConnectionFormValue F C p v)ᵀ = -matrixConnectionFormValue F C p v

def MatrixConnectionFormLocal : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)
    (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU)
    (he : ∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0),
    letI := F.topology
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (v : TangentSpace F.bundle.totalManifold p.val),
      matrixConnectionFormValue F C p.val v =
        (frameCoordinates F e p)ᵀ * connectionMatrix C e
          ⟨F.bundle.proj p.val, p.property⟩ (projectionDifferential F p.val v) *
          frameCoordinates F e p + (frameCoordinates F e p)ᵀ * frameCoordinateDerivative F e p v

def MatrixConnectionFormCurve : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)
    (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h),
    letI := F.topology
    ∀ {c : ℝ → {p : FrameTotal g // carrier p}} {J : Set ℝ} {t : ℝ}, t ∈ J → UniqueDiffWithinAt ℝ J t →
      ∀ {v : TangentSpace F.bundle.totalManifold (c t)},
        HasVelocityWithinAt F.bundle.totalManifold c J t v →
        ∀ j : Fin r,
          covariantDerivativeWithin C (fun s => F.bundle.proj (c s))
            (fun s => frameColumn F (c s) j) J t =
          evaluateFrame F (c t) (fun i => matrixConnectionFormValue F C (c t) v i j)

def MatrixConnectionFormSmooth : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)
    (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h),
    letI := F.topology
    ∀ (X : Field F.bundle.totalManifold) (p : {p : FrameTotal g // carrier p}) (i j : Fin r),
      VectorSmoothAt F.bundle.totalManifold.smoothStructure.val
        (fun q => matrixConnectionFormValue F C q (X.val q) i j) p

def MatrixConnectionFormNatural : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)
    (C : Connection B)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    {G' : Type u} [Group G'] [TopologicalSpace G']
    {L' : SmoothManifold (dim r) .euclidean G'} {H' : LieGroupStructure L'}
    {A' : G' → Mat r} {carrier' : FrameTotal g → Prop}
    (F' : FramePrincipal A' g carrier' L' H')
    (hA' : ∀ h i j, VectorSmoothAt L'.smoothStructure.val (fun k => A' k i j) h)
    (f : {p : FrameTotal g // carrier' p} → {p : FrameTotal g // carrier p}) (hframe : ∀ p, (f p).val = p.val),
    letI := F.topology
    letI := F'.topology
    ∀ (hf : IsSmoothMap F'.bundle.totalManifold F.bundle.totalManifold f) (p)
      (v : TangentSpace F'.bundle.totalManifold p),
    matrixConnectionFormValue F C (f p) (differential F'.bundle.totalManifold
      F.bundle.totalManifold f hf p v) = matrixConnectionFormValue F' C p v


/-- The constructed connection evaluates to the frame matrix form, and
its Lie coordinates can be evaluated smoothly on arbitrary smooth fields. -/
def FramePrincipalConnectionExists : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}
  (F : FramePrincipal A g carrier L H)
    (C : Connection B)
    (hC : _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (hA : ∀ h i j, VectorSmoothAt L.smoothStructure.val (fun k => A k i j) h)
    (hMul : ∀ x y, A (x * y) = A x * A y) (hInv : ∀ h, A h⁻¹ = (A h)ᵀ)
    (J : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r)
    (hJ : ∀ ξ i j, (J ξ : Mat r) i j = scalarDerivative L (fun h => A h i j) 1 ξ),
    letI := F.topology
    ∃ conn : PrincipalConnection F.bundle,
      (∀ p (v : TangentSpace F.bundle.totalManifold p),
        (J (principalOneForm F.bundle conn.form p v) : Mat r) =
          matrixConnectionFormValue F C p v) ∧
      (∀ (Y : Field F.bundle.totalManifold) p,
        VectorSmoothAt F.bundle.totalManifold.smoothStructure.val (fun q =>
          principalLieCoordinates L (principalOneForm F.bundle conn.form q (Y.val q))) p)

end Specs.Geo0702.Holonomy.FrameConnectionForm
