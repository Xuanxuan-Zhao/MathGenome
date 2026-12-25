import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphericalSides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalPolar
import Mathlib.LinearAlgebra.CrossProduct
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

namespace JointGeometry.SphericalPolar

open JointGeometry.SpaceFormSpecs (Sphere sphereDot)
open JointGeometry.SphericalTriangle
open JointGeometry.SphericalTriangleSpecs (vertexBasis vertexBasis_apply)
open JointGeometry.SphericalSides (angle_bounds side_cosine_law determinant_sine)
open P202.SpaceFormData (E)
open scoped BigOperators RealInnerProductSpace Matrix

open private point_norm point_inner_self cos_sideLength
  sideLength_next sideLength_prev cos_vertex_arccos sin_side_pos det_vertex_cyclic
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphericalSides

abbrev polar := SphericalPolarSpecs.polar

private theorem inner_eq_on_vertices {T : Triangle} {x y : E 3}
    (h : ∀ i, ⟪x, (T.vertex i).val⟫ = ⟪y, (T.vertex i).val⟫) : x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have hz : ⟪x - y, x - y⟫ = 0 := by
    calc
      ⟪x - y, x - y⟫ =
          ⟪x - y, ∑ i, ((vertexBasis T).repr (x - y)) i • vertexBasis T i⟫ :=
        congrArg (fun v => ⟪x - y, v⟫) ((vertexBasis T).sum_repr (x - y)).symm
      _ = 0 := by
        rw [inner_sum]
        simp [real_inner_smul_right, vertexBasis_apply, inner_sub_left, h]
  rw [real_inner_self_eq_norm_sq] at hz
  exact eq_zero_of_pow_eq_zero hz

private theorem eq_polarVertex_of_inward {T : Triangle} {i : Fin 3} {x : Sphere 2}
    (hx : IsInwardNormal T i x) : x = polarVertex T i := by
  let u := polarVertex T i
  have hu := polarVertex_isInwardNormal T i
  let c := ⟪x.val, (T.vertex i).val⟫ / ⟪u.val, (T.vertex i).val⟫
  have hc : 0 < c := div_pos hx.1 hu.1
  have hvec : x.val = c • u.val := by
    apply inner_eq_on_vertices (T := T)
    intro j
    rw [real_inner_smul_left]
    by_cases hj : j = i
    · subst j
      exact (div_mul_cancel₀ _ (ne_of_gt hu.1)).symm
    · have hxj : ⟪x.val, (T.vertex j).val⟫ = 0 := hx.2 j hj
      have huj : ⟪u.val, (T.vertex j).val⟫ = 0 := hu.2 j hj
      rw [hxj, huj, mul_zero]
  have hnorm := congrArg norm hvec
  rw [point_norm x, norm_smul, Real.norm_eq_abs, abs_of_pos hc, point_norm u, mul_one] at hnorm
  apply Subtype.ext
  simpa [← hnorm] using hvec

theorem existsUnique_inwardNormal (T : Triangle) (i : Fin 3) :
    ∃! x : Sphere 2, IsInwardNormal T i x :=
  ⟨polarVertex T i, polarVertex_isInwardNormal T i, fun _ => eq_polarVertex_of_inward⟩

theorem polar_polar (T : Triangle) : polar (polar T) = T := by
  have hv : (polar (polar T)).vertex = T.vertex := by
    funext i
    symm
    apply eq_polarVertex_of_inward (T := polar T) (i := i)
    constructor
    · change 0 < ⟪(T.vertex i).val, (polarVertex T i).val⟫
      rw [real_inner_comm]
      exact (polarVertex_isInwardNormal T i).1
    · intro j hj
      change ⟪(T.vertex i).val, (polarVertex T j).val⟫ = 0
      rw [real_inner_comm]
      exact (polarVertex_isInwardNormal T j).2 i hj.symm
  cases T
  generalize polar (polar _) = U at hv ⊢
  cases U
  congr

private def cross (u v : E 3) : E 3 := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

private theorem inner_eq_dot (u v : E 3) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem inner_cross_cross (u v w x : E 3) :
    ⟪cross u v, cross w x⟫ = ⟪u, w⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, w⟫ := by
  simp only [inner_eq_dot, cross]
  exact cross_dot_cross _ _ _ _

private def vertexDet (T : Triangle) : ℝ := Matrix.det (fun j k => (T.vertex j).val k)

private def orientation (T : Triangle) : ℝ := if 0 < vertexDet T then 1 else -1

private theorem orientation_sq (T : Triangle) : orientation T * orientation T = 1 := by
  unfold orientation
  split <;> norm_num

private theorem orientation_det_pos (T : Triangle) : 0 < orientation T * vertexDet T := by
  have hA := angle_bounds T 0
  have hs := Real.sin_pos_of_pos_of_lt_pi hA.1 hA.2
  have hd : 0 < |vertexDet T| := by
    change 0 < |Matrix.det (fun j k => (T.vertex j).val k)|
    rw [determinant_sine T 0]
    exact mul_pos (mul_pos (sin_side_pos T _) (sin_side_pos T _)) hs
  unfold orientation
  split
  · simpa
  · rename_i hn
    have hneg : vertexDet T < 0 := lt_of_le_of_ne (le_of_not_gt hn) (abs_pos.mp hd)
    simpa using hneg

private theorem cross_vertex_dot (T : Triangle) (i : Fin 3) :
    ⟪cross (T.vertex (i + 1)).val (T.vertex (i + 2)).val, (T.vertex i).val⟫ = vertexDet T := by
  rw [real_inner_comm, inner_eq_dot]
  change (T.vertex i).val.ofLp ⬝ᵥ ((T.vertex (i + 1)).val.ofLp ⨯₃
    (T.vertex (i + 2)).val.ofLp) = _
  rw [triple_product_eq_det]
  have hm : (![ (T.vertex i).val.ofLp, (T.vertex (i + 1)).val.ofLp,
        (T.vertex (i + 2)).val.ofLp ] : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![fun k => (T.vertex i).val k, fun k => (T.vertex (i + 1)).val k,
        fun k => (T.vertex (i + 2)).val k] := by
    ext j k
    fin_cases j <;> rfl
  rw [hm]
  exact (det_vertex_cyclic T i).symm

private theorem polarVertex_cross (T : Triangle) (i : Fin 3) :
    (polarVertex T i).val = (orientation T * (Real.sin (sideLength T i))⁻¹) •
      cross (T.vertex (i + 1)).val (T.vertex (i + 2)).val := by
  let q := T.vertex (i + 1)
  let r := T.vertex (i + 2)
  let s := Real.sin (sideLength T i)
  have hs : 0 < s := sin_side_pos T i
  have hcross : ‖cross q.val r.val‖ = s := by
    have hsq := inner_cross_cross q.val r.val q.val r.val
    rw [real_inner_self_eq_norm_sq, point_inner_self, point_inner_self,
      real_inner_comm q.val r.val] at hsq
    have hcos : ⟪q.val, r.val⟫ = Real.cos (sideLength T i) := (cos_sideLength T i).symm
    rw [hcos] at hsq
    have heq : ‖cross q.val r.val‖ ^ 2 = s ^ 2 := by
      dsimp only [s]
      nlinarith only [hsq, Real.sin_sq_add_cos_sq (sideLength T i)]
    simpa only [sq_eq_sq_iff_abs_eq_abs, abs_norm, abs_of_pos hs] using heq
  let x : Sphere 2 := ⟨(orientation T * s⁻¹) • cross q.val r.val,
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hs), hcross]
      have ho : |orientation T| = 1 := by unfold orientation; split <;> norm_num
      rw [ho, one_mul, inv_mul_cancel₀ hs.ne'])⟩
  have hx : IsInwardNormal T i x := by
    constructor
    · change 0 < ⟪(orientation T * s⁻¹) • cross q.val r.val, (T.vertex i).val⟫
      rw [real_inner_smul_left, cross_vertex_dot, mul_right_comm]
      exact mul_pos (orientation_det_pos T) (inv_pos.mpr hs)
    · intro j hj
      have hcases : j = i + 1 ∨ j = i + 2 := by omega
      change ⟪(orientation T * s⁻¹) • cross q.val r.val, (T.vertex j).val⟫ = 0
      rw [real_inner_smul_left, real_inner_comm (T.vertex j).val (cross q.val r.val), inner_eq_dot]
      rcases hcases with rfl | rfl
      · exact mul_eq_zero_of_right _ (dot_self_cross _ _)
      · exact mul_eq_zero_of_right _ (dot_cross_self _ _)
  exact congrArg Subtype.val (eq_polarVertex_of_inward hx).symm

theorem polar_sideLength (T : Triangle) (i : Fin 3) :
    sideLength (polar T) i = Real.pi - angle T i := by
  let a := sideLength T i
  let b := sideLength T (i + 1)
  let c := sideLength T (i + 2)
  have hb : Real.sin b ≠ 0 := (sin_side_pos T _).ne'
  have hc : Real.sin c ≠ 0 := (sin_side_pos T _).ne'
  have hcos : ⟪(polarVertex T (i + 1)).val, (polarVertex T (i + 2)).val⟫ =
      -Real.cos (angle T i) := by
    rw [polarVertex_cross, polarVertex_cross, real_inner_smul_left, real_inner_smul_right,
      inner_cross_cross]
    rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i by omega,
      show i + 2 + 1 = i by omega, show i + 2 + 2 = i + 1 by omega]
    rw [point_inner_self]
    have hpr : ⟪(T.vertex (i + 2)).val, (T.vertex i).val⟫ = Real.cos b := by
      rw [real_inner_comm, show b = _ by exact sideLength_next T i, cos_vertex_arccos]
    have hpq : ⟪(T.vertex i).val, (T.vertex (i + 1)).val⟫ = Real.cos c := by
      rw [show c = _ by exact sideLength_prev T i, cos_vertex_arccos]
    rw [hpr, hpq, real_inner_comm (T.vertex (i + 1)).val (T.vertex (i + 2)).val,
      ← cos_sideLength T i]
    change (orientation T * (Real.sin b)⁻¹) *
      ((orientation T * (Real.sin c)⁻¹) * (Real.cos b * Real.cos c - Real.cos a * 1)) = _
    have heq : Real.cos b * Real.cos c - Real.cos a * 1 =
        -(Real.sin b * Real.sin c * Real.cos (angle T i)) := by
      have h := side_cosine_law T i
      change Real.cos a = Real.cos b * Real.cos c +
        Real.sin b * Real.sin c * Real.cos (angle T i) at h
      linarith only [h]
    rw [heq]
    calc
      _ = orientation T * orientation T * -Real.cos (angle T i) := by
        field_simp [hb, hc]
      _ = _ := by rw [orientation_sq, one_mul]
  change Real.arccos ⟪(polarVertex T (i + 1)).val, (polarVertex T (i + 2)).val⟫ = _
  rw [hcos, Real.arccos_neg, Real.arccos_cos (angle_bounds T i).1.le (angle_bounds T i).2.le]

theorem polar_angle (T : Triangle) (i : Fin 3) :
    angle (polar T) i = Real.pi - sideLength T i := by
  have h := polar_sideLength (polar T) i
  rw [polar_polar] at h
  linarith only [h]

end JointGeometry.SphericalPolar
