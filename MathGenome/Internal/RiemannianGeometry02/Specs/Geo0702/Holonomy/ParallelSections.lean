import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.FixedVectors
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.InvariantSubbundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Induced
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Horizontal

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.ParallelSections

open _root_.Geo0702 (BasedLoop)
open _root_.Geo0702.BundleData _root_.Geo0702.FrameData
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.LieBracketData
open P202.ConnectionData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Core.OrthogonalGroup (O Mat dim CayleyGroupAtlas)
open Specs.Geo0702.Core.TransportData (basedTransportValue fiberCastValue)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.Induced
  Specs.Geo0702.Holonomy.PrincipalDifferential
  Specs.Geo0702.Holonomy.FixedVectors Specs.Geo0702.Holonomy.LoopSets

universe u v

variable {n r k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B}
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))} {H : LieGroupStructure L}

variable (Q : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g
  (fun _ => True) L H)

local notation "P" => {q : FrameTotal g // True}

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R : Representation ℝ (ULift.{u} (O r)) V} {e : V ≃L[ℝ] Euclidean k}

/-- A representative of the associated fibre over an explicitly marked point. -/
def atFrame
    (A : letI := Q.topology; SmoothRealization Q.bundle.toPrincipalBundle R S e)
    {p : M} (q : P) (hq : q.val.1 = p) (v : V) : letI := Q.topology; A.Fiber p :=
  letI := Q.topology
  fiberCastValue ((Q.projection q).trans hq) (representative A q v)

/-- An orthogonal transformation of the original fibre acts on frame
representatives by composing the frame on the left. -/
def frameImage {p : M} (a : fiberOrthogonalGroupValue (g.form p))
    (q : P) (hq : q.val.1 = p) : P := by
  let f : MetricFrame (r := r) (g.form p) := hq ▸ q.val.2
  exact ⟨⟨p, ⟨f.val.trans a.val, fun x y => (a.property (f.val x) (f.val y)).trans
    (f.property x y)⟩⟩, trivial⟩

/-- Evaluation in the associated bundle, with full holonomy acting on the
original orthonormal frames. The conditions on the connection refer to the
induced connection on the given realization of the associated quotient. -/
def HolonomyPrinciple : Prop :=
  ∀ {n r k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    {g : SmoothFiberMetric B}
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))} {H : LieGroupStructure L}
    (Q : FramePrincipal (fun h : ULift.{u} (O r) => (h.down : Mat r)) g (fun _ => True) L H)
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {R : Representation ℝ (ULift.{u} (O r)) V} {e : V ≃L[ℝ] Euclidean k},
  letI := Q.topology
  ∀ (A : SmoothRealization Q.bundle.toPrincipalBundle R S e),
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  ∀ [ConnectedSpace M] (C : Connection B) (hC : IsMetricCompatible C g.form)
    (atlas : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ)),
    IsSmoothMap L atlas.manifold ULift.down → IsSmoothMap atlas.manifold L ULift.up →
    ∀ (ω : FrameConnection Q C)
      (ρ : SmoothAlgebraRepresentation L (Module.End ℝ V)),
      Represents R ρ →
    ∀ (D : Connection A.bundle), LocalExpression A ω.connection ρ D →
      MovingFrameExpression A ω.connection ρ D →
    ∀ (b : LinearMap.BilinForm ℝ V),
      (∀ v w, b v w = b w v) → (∀ v ≠ 0, 0 < b v v) →
      (∀ h v w, b (R.linear h v) (R.linear h w) = b v w) →
    ∀ p : M,
      ∃ (gA : SmoothFiberMetric A.bundle) (hD : IsMetricCompatible D gA.form),
        (∀ q v w, gA.form (Q.bundle.proj q)
          (representative A q v) (representative A q w) = b v w) ∧
        (∀ {l h : ℝ} (γ : BasedLoop S l h p)
          (a : fiberOrthogonalGroupValue (g.form p))
          (_ : ∀ x, a.val x = basedTransportValue C γ x)
          (q : {_q : FrameTotal g // True}) (hq : q.val.1 = p) (v : V),
          basedTransportValue D γ (atFrame Q A q hq v) =
            atFrame Q A (frameImage a q hq) rfl v) ∧
        (∀ x : A.Fiber p, x ∈ fixedVectors D gA hD p ↔
          ∀ a ∈ fullHolonomyValue C g hC p, ∀ (q : {_q : FrameTotal g // True}) (hq : q.val.1 = p) v,
            atFrame Q A q hq v = x → atFrame Q A (frameImage a q hq) rfl v = x) ∧
        ∃ f : parallelSections D ≃ₗ[ℝ] fixedVectors D gA hD p,
          ∀ s, (f s).val = s.val.val p

end Specs.Geo0702.Holonomy.ParallelSections
