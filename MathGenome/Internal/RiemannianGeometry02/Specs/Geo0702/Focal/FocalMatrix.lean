import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Index.ParallelReduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Focal.FocalMatrix

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.CurveConnectionData P202.MetricData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Focal.FocalData
open Specs.Geo0702.Index.ParallelReduction

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ}

private abbrev normalProjection (c : NormalSegment D b) :=
  Specs.Geo0702.Immersion.ImmersionData.normalProjection D.immersion
    D.geometry.ambientMetric D.geometry.splitting c.point

private abbrev tangentProjection (c : NormalSegment D b) :=
  Specs.Geo0702.Immersion.ImmersionData.tangentProjection D.immersion
    D.geometry.ambientMetric D.geometry.splitting c.point

/-- The index form of a normal Jacobi field has only the terminal boundary term. -/
def FocalGreen : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b)
    (J V : c.segment.Field), c.IsNormalJacobiJet J V →
    ∃ U : c.admissibleFields, U.val.val = J ∧ ∀ W : c.admissibleFields,
      c.focalIndexForm U W = pairing h (c.segment.phase c.segment.right).1
        (V c.segment.right) (W.val.val c.segment.right)

/-- A parallel orthonormal trivialization of the perpendicular space is obtained
by choosing one coordinate axis to be the unit geodesic velocity. The operators
A and B act on the kernel of evaluation on this axis, and B is the first jet
of A. Derivatives of their columns use the inclusion into the ambient
Euclidean space and are taken from inside the segment at either endpoint. -/
def FocalMatrix : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b),
    ∃ (P : (t : Icc (0 : ℝ) b) → Euclidean m ≃ₗ[ℝ]
        TangentSpace T (c.segment.phase t).1) (i : Fin m),
    let E := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).ker
    ∃ A B : Icc (0 : ℝ) b → E →ₗ[ℝ] E,
    (∀ t x y, pairing h (c.segment.phase t).1 (P t x) (P t y) = dot x y) ∧
    (∀ t, P t (Pi.single i 1) = (c.segment.phase t).2) ∧
    (∀ x t, t ∈ Icc (0 : ℝ) b →
      HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
        (fun s => (c.segment.phaseRepresentative s).1)
        (c.segment.fieldRepresentative (fun s => P s x)) (Icc 0 b) t 0) ∧
    (∀ v : E,
      let l := c.segment.left
      let z := c.initialFiber (P l v.val)
      let x := tangentProjection c z
      let w := normalProjection c z
      c.initialFiber (P l (A l v).val) = D.immersion.differential c.point x ∧
      c.initialFiber (P l (B l v).val) =
        -D.immersion.differential c.point (D.geometry.shape c.point c.normal x) + w.val) ∧
    (∀ (v : E) (t : Icc (0 : ℝ) b),
      let X := fun (L : Icc (0 : ℝ) b → E →ₗ[ℝ] E) =>
        clampCoordinates c.segment (fun s => (L s v).val)
      let p := c.segment.phase t
      HasDerivWithinAt (X A) (B t v).val (Icc 0 b) t.val ∧
      HasDerivWithinAt (X B)
        (-(P t).symm ((ambientCurvature D).val p.1 (P t (A t v).val) p.2 p.2))
        (Icc 0 b) t.val) ∧
    (∀ J V : c.segment.Field, c.IsNormalJacobiJet J V ↔
      ∃! v : E, (∀ t, J t = P t (A t v).val) ∧ (∀ t, V t = P t (B t v).val)) ∧
    (∀ t : Icc (0 : ℝ) b, 0 < t.val →
      (Function.Bijective (A t) ↔ ¬ c.IsFocalAt t)) ∧
    (∀ (t : Icc (0 : ℝ) b) (v w : E),
      dot (A t v).val (B t w).val = dot (B t v).val (A t w).val)

end Specs.Geo0702.Focal.FocalMatrix
