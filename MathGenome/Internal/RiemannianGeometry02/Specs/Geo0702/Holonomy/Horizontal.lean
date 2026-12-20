import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCalculus
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.Horizontal

open Set Bundle Matrix
open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.LieBracketData
open P202.ConnectionData P202.CurveConnectionData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O SO Skew dim CayleyGroupAtlas)
open scoped Matrix

universe u v

section Frame

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {G : Type u} [Group G] [TopologicalSpace G]
  {L : SmoothManifold (dim r) .euclidean G} {H : LieGroupStructure L}
  {A : G → Mat r} {carrier : FrameTotal g → Prop}

variable (F : FramePrincipal A g carrier L H)

local notation "P" => {p : FrameTotal g // carrier p}

/-- The frame over the principal projection, expressed in the original bundle fiber. -/
def evaluateFrame (p : P) (z : Euclidean r) :
    letI := F.topology; E (F.bundle.proj p) :=
  letI := F.topology
  cast (congrArg E (F.projection p).symm) (p.val.2.val z)

def frameColumn (p : P) (j : Fin r) :
    letI := F.topology; E (F.bundle.proj p) :=
  evaluateFrame F p (Pi.single j 1)

/-- In the frame e, the matrix a is determined by u = e a. -/
def frameCoordinates {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU) :
    letI := F.topology; ↥(F.bundle.proj ⁻¹' U) → Mat r :=
  letI := F.topology
  fun p => fun i j => (e.basis ⟨F.bundle.proj p.val, p.property⟩).equivFun
    (frameColumn F p.val j) i

def frameCoordinateDerivative {U : Set M} {hU : IsOpen U}
    (e : LocalFrame B U hU) :
    letI := F.topology
    (p : ↥(F.bundle.proj ⁻¹' U)) → TangentSpace F.bundle.totalManifold p.val → Mat r :=
  letI := F.topology
  fun p v => fun i j => scalarDerivative F.bundle.totalManifold
    (_root_.SmoothManifolds.FrameData.totalize (fun q => frameCoordinates F e q i j)) p.val v

def projectionDifferential (p : P) :
    letI := F.topology
    TangentSpace F.bundle.totalManifold p →ₗ[ℝ] TangentSpace S (F.bundle.proj p) :=
  letI := F.topology
  differential F.bundle.totalManifold S F.bundle.proj F.bundle.smooth_proj p

/-- The matrix-valued form uses the differential of the matrix representation
at the group identity to encode the Lie algebra. -/
structure FrameConnection (C : Connection B) where
  connection : letI := F.topology; PrincipalConnection F.bundle
  lieMatrix : PrincipalLieAlgebra L ≃ₗ[ℝ] Skew r
  lieMatrix_apply : ∀ ξ i j, (lieMatrix ξ : Mat r) i j =
    scalarDerivative L (fun h => A h i j) 1 ξ
  local_formula :
    letI := F.topology
    ∀ {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU),
    (∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) →
    ∀ (p : ↥(F.bundle.proj ⁻¹' U)) (v : TangentSpace F.bundle.totalManifold p.val),
      let a := frameCoordinates F e p
      (lieMatrix (principalOneForm F.bundle connection.form p.val v) : Mat r) =
        aᵀ * connectionMatrix C e ⟨F.bundle.proj p.val, p.property⟩
          (projectionDifferential F p.val v) * a +
        aᵀ * frameCoordinateDerivative F e p v
  curve_formula :
    letI := F.topology
    ∀ {c : ℝ → P} {J : Set ℝ} {t : ℝ},
    t ∈ J → UniqueDiffWithinAt ℝ J t →
    ∀ {v : TangentSpace F.bundle.totalManifold (c t)},
      HasVelocityWithinAt F.bundle.totalManifold c J t v →
      ∀ j : Fin r,
        covariantDerivativeWithin C (fun s => F.bundle.proj (c s))
          (fun s => frameColumn F (c s) j) J t =
        evaluateFrame F (c t)
          (fun i => (lieMatrix (principalOneForm F.bundle connection.form (c t) v) : Mat r) i j)
  horizontalLift :
    letI := F.topology
    ∀ p : P,
    TangentSpace S (F.bundle.proj p) ≃ₗ[ℝ] horizontalSpace F.bundle connection p
  horizontalLift_projects :
    letI := F.topology
    ∀ p x,
    projectionDifferential F p ((horizontalLift p x).val) = x
  horizontalLift_smooth :
    letI := F.topology
    ∀ {U : Set M} {hU : IsOpen U}
    (X : LocalSection (tangentBundle S) U hU),
    ManifoldSmooth (openSubsetAtlas F.bundle.totalManifold.smoothStructure.val
      (F.bundle.proj ⁻¹' U) (hU.preimage F.bundle.continuous_proj))
      (tangentBundle F.bundle.totalManifold).totalManifold.smoothStructure.val
      (fun p => (⟨p.val, (horizontalLift p.val (X.val ⟨F.bundle.proj p.val, p.property⟩)).val⟩ :
        TotalSpace (Euclidean (n + dim r)) (TangentSpace F.bundle.totalManifold)))
  horizontalLift_equivariant :
    letI := F.topology
    ∀ (p : P) (h : G) (x : TangentSpace S (F.bundle.proj p)),
    principalRightDifferential F.bundle h p ((horizontalLift p x).val) =
      (horizontalLift (F.bundle.action.act p h) ((F.bundle.proj_act p h).symm ▸ x)).val

end Frame

section Existence

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}

/-- The positive frames carry the restriction of the matrix-valued form
on all orthonormal frames. Both forms act on full tangent spaces. -/
def FrameConnections (g : SmoothFiberMetric B) (C : Connection B) : Prop :=
  ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
    (H : LieGroupStructure L)
    (F : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g (fun _ => True) L H)
    (ω : FrameConnection F C),
    ∀ o : BundleOrientation B,
      ∃ (L₀ : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r)))
        (H₀ : LieGroupStructure L₀)
        (F₀ : FramePrincipal (fun h : ULift.{u} (SO r) => (h.down : Mat r))
          g (IsPositiveFrame o) L₀ H₀)
        (ω₀ : FrameConnection F₀ C),
        letI := F.topology
        letI := F₀.topology
        ∃ (hi : IsSmoothMap F₀.bundle.totalManifold F.bundle.totalManifold
          (fun p => ⟨p.val, trivial⟩)),
        ∀ p v, (ω₀.lieMatrix (principalOneForm F₀.bundle ω₀.connection.form p v) : Mat r) =
          (ω.lieMatrix (principalOneForm F.bundle ω.connection.form ⟨p.val, trivial⟩
            (differential F₀.bundle.totalManifold F.bundle.totalManifold
              (fun q => ⟨q.val, trivial⟩) hi p v)) : Mat r)

/-- In an orthonormal frame the connection matrix is obtained by pairing
the differentiated column with the row frame vector. -/
def ConnectionMatrixPairing : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    {U : Set M} {hU : IsOpen U} (e : LocalFrame B U hU),
    (∀ x : U, ∀ i j, g.form x.val (e.basis x i) (e.basis x j) =
      if i = j then 1 else 0) →
    ∀ (x : U) (v : TangentSpace S x.val) (i j : Fin r),
      connectionMatrix C e x v i j =
        g.form x.val (pointDerivative C
          (_root_.SmoothManifolds.SectionExtension.totalSection (e.section_ j)) x.val v)
          (e.basis x i)

def FrameConnectionsExist : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B),
    _root_.Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form → FrameConnections g C

def LeviCivitaFrameConnectionsExist : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)), P202.LeviCivitaData.IsLeviCivita g C →
      FrameConnections g C

end Existence
end Specs.Geo0702.Holonomy.Horizontal
