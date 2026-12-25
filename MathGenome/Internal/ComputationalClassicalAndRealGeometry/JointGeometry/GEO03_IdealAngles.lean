import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_KleinTriangle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_IdealAngles
import Batteries.Tactic.OpenPrivate

/-! Continuity of the hyperbolic vertex angles through ideal limits. -/

set_option autoImplicit false

noncomputable section

namespace JointGeometry.IdealAngles

open Filter IdealAnglesSpecs KleinTriangleSpecs
open P202.HyperboloidData (Spatial spatialDot)
open scoped Topology

open private lift_fderiv_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_KleinTriangle

private def pairing (x u v : Spatial 2) : ℝ :=
  (1 - spatialDot x x) * spatialDot u v + spatialDot x u * spatialDot x v

theorem tangentPairing_scaled : tangentPairing_scaledType := by
  intro x hx u v
  let r := Real.sqrt (1 - spatialDot x x)
  have hr : 0 < r := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hr2 : r ^ 2 = 1 - spatialDot x x := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  unfold tangentPairing
  rw [lift_fderiv_apply hx u, lift_fderiv_apply hx v]
  let a := spatialDot x u / r ^ 3
  let b := spatialDot x v / r ^ 3
  change (1 - spatialDot x x) ^ 2 *
    (spatialDot (a • x + r⁻¹ • u) (b • x + r⁻¹ • v) - a * b) =
      pairing x u v
  have expand :
      spatialDot (a • x + r⁻¹ • u) (b • x + r⁻¹ • v) - a * b =
        -(1 - spatialDot x x) * a * b + r⁻¹ * (a * spatialDot x v + b * spatialDot x u) +
          r⁻¹ ^ 2 * spatialDot u v := by
    simp only [spatialDot, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [expand]
  unfold pairing
  rw [← hr2]
  dsimp only [a, b]
  field_simp [hr.ne']
  ring

private theorem dot_self_pos {u : Spatial 2} (hu : u ≠ 0) : 0 < spatialDot u u := by
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  unfold spatialDot
  exact lt_of_lt_of_le (mul_self_pos.mpr hj)
    (Finset.single_le_sum (f := fun i => u i * u i)
      (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ j))

private theorem inward_dot_neg {x y : Spatial 2}
    (hx : spatialDot x x = 1) (hy : y ∈ closedDisk) (hne : y ≠ x) :
    spatialDot x (y - x) < 0 := by
  have hpos := dot_self_pos (sub_ne_zero.mpr hne)
  have hid : 2 * spatialDot x (y - x) =
      spatialDot y y - spatialDot x x - spatialDot (y - x) (y - x) := by
    simp only [spatialDot, Fin.sum_univ_two, Pi.sub_apply]
    ring
  change spatialDot y y ≤ 1 at hy
  linarith

private theorem pairing_self_pos {x y : Spatial 2}
    (hx : x ∈ closedDisk) (hy : y ∈ closedDisk) (hne : y ≠ x) :
    0 < pairing x (y - x) (y - x) := by
  change spatialDot x x ≤ 1 at hx
  rcases hx.lt_or_eq with h | h
  · unfold pairing
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr h) (dot_self_pos (sub_ne_zero.mpr hne))) (mul_self_nonneg _)
  · have hd := inward_dot_neg h hy hne
    simpa [pairing, h] using mul_self_pos.mpr hd.ne

private def normalizedAngle (x u v : Spatial 2) : ℝ :=
  Real.arccos (pairing x u v /
    (Real.sqrt (pairing x u u) * Real.sqrt (pairing x v v)))

private theorem vertex_ne (T : Triangle) (i j : Fin 3) (hj : j ≠ 0) :
    T.vertex (i + j) ≠ T.vertex i :=
  T.independent.injective.ne (fun h => hj (add_left_cancel (h.trans (add_zero i).symm)))

private theorem angle_eq_normalized (T : Triangle) (i : Fin 3) :
    angle T i = normalizedAngle (T.vertex i)
      (T.vertex (i + 1) - T.vertex i) (T.vertex (i + 2) - T.vertex i) := by
  let x := T.vertex i
  let u := T.vertex (i + 1) - x
  let v := T.vertex (i + 2) - x
  change (if spatialDot x x < 1 then
    Real.arccos (tangentPairing x u v /
      (Real.sqrt (tangentPairing x u u) * Real.sqrt (tangentPairing x v v))) else 0) =
    normalizedAngle x u v
  by_cases hx : spatialDot x x < 1
  · rw [ite_eq_left hx]
    unfold normalizedAngle
    have hq : 0 < 1 - spatialDot x x := sub_pos.mpr hx
    have scaled (w z : Spatial 2) :
        pairing x w z = (1 - spatialDot x x) ^ 2 * tangentPairing x w z :=
      (tangentPairing_scaled x hx w z).symm
    rw [scaled u v, scaled u u, scaled v v]
    simp only [Real.sqrt_mul (sq_nonneg (1 - spatialDot x x)), Real.sqrt_sq hq.le]
    congr 1
    rw [show (1 - spatialDot x x) * Real.sqrt (tangentPairing x u u) *
          ((1 - spatialDot x x) * Real.sqrt (tangentPairing x v v)) =
        (1 - spatialDot x x) ^ 2 *
          (Real.sqrt (tangentPairing x u u) * Real.sqrt (tangentPairing x v v)) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hq.ne')]
  · rw [ite_eq_right hx]
    have hle : spatialDot x x ≤ 1 := T.mem_closedDisk i
    have heq : spatialDot x x = 1 := le_antisymm hle (le_of_not_gt hx)
    have hu : spatialDot x u < 0 :=
      inward_dot_neg heq (T.mem_closedDisk (i + 1)) (vertex_ne T i 1 (by decide))
    have hv : spatialDot x v < 0 :=
      inward_dot_neg heq (T.mem_closedDisk (i + 2)) (vertex_ne T i 2 (by decide))
    unfold normalizedAngle pairing
    simp only [heq, sub_self, zero_mul, zero_add, Real.sqrt_mul_self_eq_abs,
      abs_of_neg hu, abs_of_neg hv, neg_mul_neg]
    rw [div_self (mul_ne_zero hu.ne hv.ne), Real.arccos_one]

private theorem tendsto_pairing {ι : Type} {l : Filter ι}
    {x u v : ι → Spatial 2} {X U V : Spatial 2}
    (hx : Tendsto x l (𝓝 X)) (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun a => pairing (x a) (u a) (v a)) l (𝓝 (pairing X U V)) := by
  have coord {f : ι → Spatial 2} {F : Spatial 2} (h : Tendsto f l (𝓝 F))
      (j : Fin 2) : Tendsto (fun a => f a j) l (𝓝 (F j)) :=
    ((continuous_apply j).tendsto F).comp h
  have dot {f g : ι → Spatial 2} {F G : Spatial 2}
      (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) :
      Tendsto (fun a => spatialDot (f a) (g a)) l (𝓝 (spatialDot F G)) := by
    simpa only [spatialDot, Fin.sum_univ_two] using
      ((coord hf 0).mul (coord hg 0)).add ((coord hf 1).mul (coord hg 1))
  exact ((tendsto_const_nhds.sub (dot hx hx)).mul (dot hu hv)).add
    ((dot hx hu).mul (dot hx hv))

theorem angle_tendsto : angle_tendstoType := by
  intro ι l T L _hfinite h i
  let x := fun a => (T a).vertex i
  let u := fun a => (T a).vertex (i + 1) - x a
  let v := fun a => (T a).vertex (i + 2) - x a
  let X := L.vertex i
  let U := L.vertex (i + 1) - X
  let V := L.vertex (i + 2) - X
  have hx : Tendsto x l (𝓝 X) := h i
  have hu : Tendsto u l (𝓝 U) := (h (i + 1)).sub hx
  have hv : Tendsto v l (𝓝 V) := (h (i + 2)).sub hx
  have hpp : 0 < pairing X U U :=
    pairing_self_pos (L.mem_closedDisk i) (L.mem_closedDisk (i + 1))
      (vertex_ne L i 1 (by decide))
  have hqq : 0 < pairing X V V :=
    pairing_self_pos (L.mem_closedDisk i) (L.mem_closedDisk (i + 2))
      (vertex_ne L i 2 (by decide))
  have hsqrt (w : ℝ) := Real.continuous_sqrt.tendsto w
  have ht : Tendsto (fun a => normalizedAngle (x a) (u a) (v a)) l
      (𝓝 (normalizedAngle X U V)) :=
    Real.continuous_arccos.continuousAt.tendsto.comp
      ((tendsto_pairing hx hu hv).div
        (((hsqrt _).comp (tendsto_pairing hx hu hu)).mul
         ((hsqrt _).comp (tendsto_pairing hx hv hv)))
        (mul_ne_zero (Real.sqrt_pos.2 hpp).ne' (Real.sqrt_pos.2 hqq).ne'))
  simpa only [x, u, v, X, U, V, ← angle_eq_normalized] using ht

end JointGeometry.IdealAngles
