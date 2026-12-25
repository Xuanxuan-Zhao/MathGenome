import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SpaceForms
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_KleinTriangle
import Mathlib.Analysis.Convex.Topology

/-! Triangles in the Klein disk and their hyperbolic angles and area. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.KleinTriangle

open P202.HyperboloidData (Spatial Ambient spatialDot)
open Set

abbrev openDisk := KleinTriangleSpecs.openDisk
abbrev closedDisk := KleinTriangleSpecs.closedDisk
abbrev Triangle := KleinTriangleSpecs.Triangle
abbrev project := KleinTriangleSpecs.project
abbrev lift := KleinTriangleSpecs.lift
abbrev diskRegion := KleinTriangleSpecs.diskRegion
abbrev region := KleinTriangleSpecs.region
abbrev tangentPairing := KleinTriangleSpecs.tangentPairing
abbrev angle := KleinTriangleSpecs.angle
abbrev area := @KleinTriangleSpecs.area

private theorem lift_fderiv_apply {x : Spatial 2} (hx : x ∈ openDisk) (u : Spatial 2) :
    fderiv ℝ lift x u =
      let r := Real.sqrt (1 - spatialDot x x)
      let a := spatialDot x u / r ^ 3
      (a • x + r⁻¹ • u, a) := by
  change spatialDot x x < 1 at hx
  let q : Spatial 2 → ℝ := fun y => 1 - spatialDot y y
  let r : ℝ := Real.sqrt (q x)
  let a : ℝ := spatialDot x u / r ^ 3
  have hq : 0 < q x := sub_pos.mpr hx
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hqd : DifferentiableAt ℝ q x := by
    unfold q spatialDot
    simp only [Fin.sum_univ_two]
    fun_prop
  have hrd : DifferentiableAt ℝ (fun y => (Real.sqrt (q y))⁻¹) x :=
    (hqd.sqrt hq.ne').inv hr.ne'
  have hld : DifferentiableAt ℝ lift x := by
    exact (hrd.smul differentiableAt_id).prodMk hrd
  let line : ℝ → Spatial 2 := fun t => x + t • u
  have hline : HasDerivAt line u 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hcoord (i : Fin 2) :
      HasDerivAt (fun t : ℝ => x i + t * u i) (u i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (x i)
  have hqline : HasDerivAt (q ∘ line) (-2 * spatialDot x u) 0 := by
    change HasDerivAt
      (fun t : ℝ => 1 - ∑ i : Fin 2, (x i + t * u i) * (x i + t * u i))
      (-2 * spatialDot x u) 0
    simp only [spatialDot, Fin.sum_univ_two]
    convert ((hcoord 0).mul (hcoord 0) |>.add ((hcoord 1).mul (hcoord 1))).const_sub
      (1 : ℝ) using 1
    simp
    ring
  have hqline_pos : 0 < (q ∘ line) 0 := by
    simpa [line] using hq
  have hsline : HasDerivAt (fun t => (Real.sqrt ((q ∘ line) t))⁻¹) a 0 := by
    have hrline : 0 < Real.sqrt ((q ∘ line) 0) := Real.sqrt_pos.2 hqline_pos
    convert (hqline.sqrt hqline_pos.ne').inv hrline.ne' using 1
    simp only [Function.comp_apply, line, zero_smul, add_zero]
    change spatialDot x u / r ^ 3 = -((-2 * spatialDot x u) / (2 * r)) / r ^ 2
    field_simp
  have hlift_line : HasDerivAt (lift ∘ line) (a • x + r⁻¹ • u, a) 0 := by
    simpa only [Function.comp_def, lift, KleinTriangleSpecs.lift, q, line,
      zero_smul, add_zero, r, add_comm, Pi.smul_apply'] using (hsline.smul hline).prodMk hsline
  have hld_at : HasFDerivAt lift (fderiv ℝ lift x) (line 0) := by
    simpa [line] using hld.hasFDerivAt
  have hlift_at := hld_at.comp_hasDerivAt (0 : ℝ) hline
  exact hlift_at.deriv.symm.trans hlift_line.deriv

private theorem lift_mem_upperSheet {x : Spatial 2} (hx : x ∈ openDisk) :
    lift x ∈ P202.HyperboloidData.upperSheet 2 1 := by
  change spatialDot x x < 1 at hx
  let r := Real.sqrt (1 - spatialDot x x)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hr2 : r ^ 2 = 1 - spatialDot x x := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  refine ⟨?_, inv_pos.mpr hr⟩
  change spatialDot (r⁻¹ • x) (r⁻¹ • x) - r⁻¹ * r⁻¹ = -((1 : ℝ) ^ 2)
  simp only [spatialDot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hr2 ⊢
  field_simp
  linear_combination hr2

private theorem lift_fderiv_mem_tangent {x : Spatial 2} (hx : x ∈ openDisk) (u : Spatial 2) :
    fderiv ℝ lift x u ∈ P202.HyperboloidData.tangentPlane (lift x) := by
  rw [lift_fderiv_apply hx]
  change spatialDot x x < 1 at hx
  let r := Real.sqrt (1 - spatialDot x x)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hr2 : r ^ 2 = 1 - spatialDot x x := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  change spatialDot (r⁻¹ • x) ((spatialDot x u / r ^ 3) • x + r⁻¹ • u) -
    r⁻¹ * (spatialDot x u / r ^ 3) = 0
  simp only [spatialDot, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hr2 ⊢
  field_simp
  linear_combination (x 0 * u 0 + x 1 * u 1) * hr2

private theorem lift_fderiv_ne_zero {x u : Spatial 2} (hx : x ∈ openDisk) (hu : u ≠ 0) :
    fderiv ℝ lift x u ≠ 0 := by
  rw [lift_fderiv_apply hx]
  change spatialDot x x < 1 at hx
  let r := Real.sqrt (1 - spatialDot x x)
  let a := spatialDot x u / r ^ 3
  change (a • x + r⁻¹ • u, a) ≠ 0
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hx)
  intro h
  have ha : a = 0 := congrArg Prod.snd h
  have hsp : a • x + r⁻¹ • u = 0 := congrArg Prod.fst h
  rw [ha, zero_smul, zero_add] at hsp
  exact hu ((smul_eq_zero.mp hsp).resolve_left (inv_ne_zero hr.ne'))

/-- At a finite vertex the angle is the shared hyperboloid tangent-plane angle. -/
theorem angle_eq_hyperboloidAngle {T : Triangle} {i : Fin 3}
    (hx : T.vertex i ∈ openDisk) :
    let x := T.vertex i
    let p : SpaceForms.Hyperboloid 2 := ⟨lift x, lift_mem_upperSheet hx⟩
    let u := T.vertex (i + 1) - x
    let v := T.vertex (i + 2) - x
    let du : ↥(SpaceForms.hyperboloidTangentPlane p) :=
      ⟨fderiv ℝ lift x u, lift_fderiv_mem_tangent hx u⟩
    let dv : ↥(SpaceForms.hyperboloidTangentPlane p) :=
      ⟨fderiv ℝ lift x v, lift_fderiv_mem_tangent hx v⟩
    ∃ (hu : du.val ≠ 0) (hv : dv.val ≠ 0),
      angle T i = SpaceForms.hyperboloidAngle p du dv hu hv := by
  dsimp only
  have index_ne (j : Fin 3) (hj : j ≠ 0) : i + j ≠ i := by
    intro he
    exact hj (add_left_cancel (he.trans (add_zero i).symm))
  refine ⟨lift_fderiv_ne_zero hx (sub_ne_zero.mpr (T.independent.injective.ne
      (index_ne 1 (by decide)))),
    lift_fderiv_ne_zero hx (sub_ne_zero.mpr (T.independent.injective.ne
      (index_ne 2 (by decide)))), ?_⟩
  exact ite_eq_left hx

/-- The pulled-back convex hull is Borel even when a vertex is ideal. -/
theorem measurableSet_region (T : Triangle) :
    @MeasurableSet (SpaceForms.Hyperboloid 2) (borel _) (region T) := by
  let : MeasurableSpace (SpaceForms.Hyperboloid 2) := borel _
  let : BorelSpace (SpaceForms.Hyperboloid 2) := ⟨rfl⟩
  have hp : Continuous project := by
    have ht : Continuous (fun p : SpaceForms.Hyperboloid 2 => p.val.2) :=
      continuous_snd.comp continuous_subtype_val
    have hs : Continuous (fun p : SpaceForms.Hyperboloid 2 => p.val.1) :=
      continuous_fst.comp continuous_subtype_val
    exact (ht.inv₀ fun p => p.property.2.ne').smul hs
  have hd : IsOpen openDisk := by
    have hnorm : Continuous (fun x : Spatial 2 => spatialDot x x) := by
      simp only [spatialDot, Fin.sum_univ_two]
      fun_prop
    exact isOpen_lt hnorm continuous_const
  have hh : IsClosed (convexHull ℝ (range T.vertex)) :=
    (finite_range T.vertex).isClosed_convexHull ℝ
  exact hp.measurable (hh.measurableSet.inter hd.measurableSet)

end JointGeometry.KleinTriangle
