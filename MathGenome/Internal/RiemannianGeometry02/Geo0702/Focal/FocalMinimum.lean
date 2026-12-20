import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalMinimum
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalPositivity
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Focal.FocalMinimum

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.Geometry
open Specs.Geo0702.Index.IndexData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.FocalMinimum

open private dot_single from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction

universe u

private theorem focalIndexForm_symm
    {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b)
    (U W : c.admissibleFields) :
    c.focalIndexForm U W = c.focalIndexForm W U := by
  have hintegral : indexIntegral h (ambientCurvature D) c.segment U.val.val W.val.val =
      indexIntegral h (ambientCurvature D) c.segment W.val.val U.val.val :=
    SecondVariation.indexForm_symmetric h D.geometry.ambientLeviCivita
      D.geometry.isAmbientLeviCivita (ambientCurvature D)
      (CurvatureAlgebra.curvatureFiber_apply D.geometry.ambientLeviCivita)
      (baseCurve c.segment) 0 b (extendField c.segment U.val.val) (extendField c.segment W.val.val)
  have hshape : pairing g c.point
      (D.geometry.shape c.point c.normal (c.initialProjection U.val.val))
      (c.initialProjection W.val.val) =
    pairing g c.point (D.geometry.shape c.point c.normal (c.initialProjection W.val.val))
      (c.initialProjection U.val.val) :=
    (Geo0702.Immersion.ImmersionGeometry.shape_selfAdjoint D.geometry c.point c.normal
      (c.initialProjection U.val.val) (c.initialProjection W.val.val)).trans
      (g.symmetric c.point _ _)
  rw [Geo0702.Focal.FocalData.NormalSegment.focalIndexForm_apply,
    Geo0702.Focal.FocalData.NormalSegment.focalIndexForm_apply, hintegral, hshape]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem focalMinimum : FocalMinimum.{u} := by
  intro n m M N _ _ S T f g h D b c hfree z
  obtain ⟨P, i, A, B, hiso, haxis, _, _, _, hfields, hinvert, _⟩ :=
    Geo0702.Focal.FocalMatrix.focalMatrix c
  let r := c.segment.right
  let y := (P r).symm z.val
  have hy : y i = 0 := by
    rw [← dot_single y i, ← hiso r, haxis]
    dsimp only [y]
    rw [LinearEquiv.apply_symm_apply]
    exact (h.symmetric _ _ _).trans z.property
  have hr : 0 < r.val := c.segment.ordered
  have hbij := (hinvert r hr).mpr (hfree r hr)
  obtain ⟨v, hv⟩ := hbij.2 ⟨y, hy⟩
  let J : c.segment.Field := fun t => P t (A t v).val
  let V : c.segment.Field := fun t => P t (B t v).val
  have hparameters : ∃! w, (∀ t, J t = P t (A t w).val) ∧
      (∀ t, V t = P t (B t w).val) := by
    refine ⟨v, ⟨fun _ => rfl, fun _ => rfl⟩, fun w hw => hbij.1 ?_⟩
    exact Subtype.ext ((P r).injective (hw.1 r).symm)
  have hJV := (hfields J V).mpr hparameters
  have hend : J r = z.val := by
    change P r (A r v).val = z.val
    rw [hv]
    exact (P r).apply_symm_apply z.val
  obtain ⟨U, hU, hgreen⟩ := Geo0702.Focal.FocalMatrix.focalGreen c J V hJV
  have hUr : U.val.val r = z.val := by rw [hU, hend]
  refine ⟨U, ?_, hUr, ?_, ?_⟩
  · rw [hU]
    exact ⟨V, hJV⟩
  · intro K hK hKr
    obtain ⟨V', hKV'⟩ := hK
    obtain ⟨w, hw, _⟩ := (hfields K V').mp hKV'
    have hwv : w = v := hbij.1 (Subtype.ext ((P r).injective
      ((hw.1 r).symm.trans (hKr.trans hend.symm))))
    rw [hU]
    exact funext fun t => (hw.1 t).trans (by rw [hwv])
  · intro W hWr hne
    let fiberAddCommGroup (t : Icc (0 : ℝ) b) :
        AddCommGroup (TangentSpace T (c.segment.phase t).1) :=
      Submodule.addCommGroup (pointDerivations (germEvaluation T (c.segment.phase t).1))
    letI : AddCommGroup c.segment.Field := @Pi.addCommGroup _ _ fiberAddCommGroup
    letI : AddCommGroup (piecewiseC1Fields c.segment) :=
      Submodule.addCommGroup (piecewiseC1Fields c.segment)
    letI : AddCommGroup c.admissibleFields := Submodule.addCommGroup c.admissibleFields
    let E : c.admissibleFields := W - U
    have hEr : E.val.val r = 0 := by
      change W.val.val r - U.val.val r = 0
      rw [hWr, hUr, sub_self]
    have hUE : c.focalIndexForm U E = 0 := by
      rw [hgreen, hEr, map_zero]
    have hEU : c.focalIndexForm E U = 0 := (focalIndexForm_symm c E U).trans hUE
    have hpos := Geo0702.Focal.FocalPositivity.focalPositivity c hfree E hEr
      (sub_ne_zero.mpr hne)
    have hW : W = U + E := by
      dsimp only [E]
      rw [add_comm U, sub_add_cancel]
    calc
      c.focalIndexForm U U < c.focalIndexForm U U + c.focalIndexForm E E := by
        linarith
      _ = c.focalIndexForm W W := by
        conv_rhs => rw [hW]
        simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
          hUE, hEU, add_zero, zero_add]

end Geo0702.Focal.FocalMinimum
