import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Specs.Geo0702.Focal.FocalEndpoint

open Set Filter
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.CurveConnectionData P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Index.ParallelReduction

universe u

/-- The initial endpoint limits for factorization by the normal Jacobi tensor.
The filter approaches zero through strictly positive times of the segment. -/
def FocalEndpoint : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b)
    (P : (t : Icc (0 : ℝ) b) → Euclidean m ≃ₗ[ℝ]
        TangentSpace T (c.segment.phase t).1) (i : Fin m),
    let E := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).ker
    let K := (P c.segment.left).trans c.initialFiber
    let pr := Specs.Geo0702.Immersion.ImmersionData.tangentProjection D.immersion
      D.geometry.ambientMetric D.geometry.splitting c.point
    let nr := Specs.Geo0702.Immersion.ImmersionData.normalProjection D.immersion
      D.geometry.ambientMetric D.geometry.splitting c.point
    ∀ A B : Icc (0 : ℝ) b → E →ₗ[ℝ] E,
    (∀ t x y, pairing h (c.segment.phase t).1 (P t x) (P t y) = dot x y) →
    (∀ t, P t (Pi.single i 1) = (c.segment.phase t).2) →
    (∀ x t, t ∈ Icc (0 : ℝ) b →
      HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
        (fun s => (c.segment.phaseRepresentative s).1)
        (c.segment.fieldRepresentative (fun s => P s x)) (Icc 0 b) t 0) →
    (∀ v : E,
      K (A c.segment.left v).val = D.immersion.differential c.point (pr (K v.val)) ∧
      K (B c.segment.left v).val =
        -D.immersion.differential c.point (D.geometry.shape c.point c.normal (pr (K v.val))) +
          (nr (K v.val)).val) →
    (∀ (v : E) (t : Icc (0 : ℝ) b),
      let X := fun (L : Icc (0 : ℝ) b → E →ₗ[ℝ] E) =>
        clampCoordinates c.segment (fun s => (L s v).val)
      let p := c.segment.phase t
      HasDerivWithinAt (X A) (B t v).val (Icc 0 b) t.val ∧
      HasDerivWithinAt (X B)
        (-(P t).symm ((ambientCurvature D).val p.1 (P t (A t v).val) p.2 p.2))
        (Icc 0 b) t.val) →
    (∀ t : Icc (0 : ℝ) b, 0 < t.val → (Function.Bijective (A t) ↔ ¬ c.IsFocalAt t)) →
    (∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c.IsFocalAt t) →
    ∀ W : c.admissibleFields,
    let J := {t : Icc (0 : ℝ) b // 0 < t.val}
    let l : Filter J := comap (fun t => t.val.val) (𝓝 0)
    ∃ F : J → E,
      (∀ t : J, P t.val (A t.val (F t)).val = W.val.val t.val) ∧
      (∃ C : ℝ, ∀ᶠ t in l, ‖F t‖ ≤ C) ∧
      Tendsto (fun t : J => (A c.segment.left (F t)).val) l
        (𝓝 ((P c.segment.left).symm (W.val.val c.segment.left))) ∧
      Tendsto (fun t : J => dot (A t.val (F t)).val (B t.val (F t)).val) l
        (𝓝 (-pairing g c.point
          (D.geometry.shape c.point c.normal (c.initialProjection W.val.val))
          (c.initialProjection W.val.val)))

end Specs.Geo0702.Focal.FocalEndpoint
