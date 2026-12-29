import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GGaugeBody
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import Mathlib.Analysis.InnerProductSpace.Dual

open scoped Pointwise RealInnerProductSpace Topology
open Metric
universe u
namespace A056.Geometry
variable {n : ℕ}

theorem gauge_diamond_eq_support (K : ConvexBody (E n))
    (h : 0 ∈ interior (K : Set (E n))) (y : E n) :
    gauge (diamondPolar K) y = bodySupport K y := by
  obtain ⟨_, _, _, _, hp, _⟩ := diamondPolar_body K.isCompact K.convex h
  have ha := absorbent_nhds_zero (𝕜 := ℝ) (mem_interior_iff_mem_nhds.mp hp)
  have hn : 0 ≤ bodySupport K y := by
    simpa using inner_le_bodySupport (K := K) (interior_subset h) y
  have test (t : ℝ) (ht : 0 < t) :
      t⁻¹ • y ∈ diamondPolar K ↔ bodySupport K y ≤ t := by
    have aux (x : E n) : ⟪t⁻¹ • y, x⟫ ≤ 1 ↔ ⟪x, y⟫ ≤ t := by
      rw [real_inner_smul_left, real_inner_comm y, inv_mul_le_iff₀ ht, mul_one]
    constructor
    · intro hm
      obtain ⟨x, hx, he⟩ := (support_max K y).1
      exact he ▸ (aux x).mp (hm x hx)
    · exact fun ht' x hx => (aux x).mpr ((inner_le_bodySupport hx y).trans ht')
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    have ht0 := hn.trans_lt ht
    exact gauge_le_of_mem ht0.le ((Set.mem_smul_set_iff_inv_smul_mem₀ ht0.ne' _ _).mpr
      ((test t ht0).mpr ht.le))
  · apply le_of_forall_gt_imp_ge_of_dense
    intro t ht
    obtain ⟨r, hr, hrt, hm⟩ := exists_lt_of_gauge_lt ha ht
    exact le_trans ((test r hr).mp ((Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mp hm)) hrt.le

theorem gauge_mem_body (K : ConvexBody (E n)) (h : 0 ∈ interior (K : Set (E n)))
    (x : E n) : gauge K x ≤ 1 ↔ x ∈ K := by
  rw [gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp h),
    K.isClosed.closure_eq]
  rfl

theorem gauge_body : GGaugeBodySpec.gauge_body := by
  intro n K h
  have hh := mem_interior_iff_mem_nhds.mp h
  have ha : Absorbent ℝ (K : Set (E n)) := absorbent_nhds_zero hh
  refine ⟨?_, continuous_gauge K.convex hh, gauge_add_le K.convex ha,
    fun _ ht x => gauge_smul_of_nonneg ht x,
    fun x => ⟨gauge_nonneg x, gauge_eq_zero ha (K.isCompact.isVonNBounded ℝ)⟩,
    Set.ext (gauge_mem_body K h)⟩
  obtain ⟨_, _, hv, hc, hp, hb⟩ := diamondPolar_body K.isCompact K.convex h
  let P : ConvexBody (E n) := ⟨diamondPolar K, hv, hc, ⟨0, interior_subset hp⟩⟩
  refine ⟨P, rfl, funext fun x => ?_⟩
  have he := gauge_diamond_eq_support P hp x
  rw [show diamondPolar P = (K : Set (E n)) from hb] at he
  exact he

private theorem symmetric_image {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃ₗ[ℝ] E n) :
    e '' closedBall 0 1 = -(e '' closedBall 0 1) := by
  ext x
  simp only [Set.mem_neg, e.image_eq_preimage_symm, Set.mem_preimage, map_neg,
    mem_closedBall_zero_iff, norm_neg]

private theorem norm_copy (V : Type) [AddCommGroup V] [Module ℝ V]
    (f : V → ℝ) (hn : ∀ x, 0 ≤ f x)
    (hs : ∀ (a : ℝ) x, f (a • x) = ‖a‖ * f x)
    (ht : ∀ x y, f (x + y) ≤ f x + f y)
    (hz : ∀ x, f x = 0 ↔ x = 0) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (e : X ≃ₗ[ℝ] V), ∀ x, ‖x‖ = f (e x) := by
  letI : Norm V := ⟨f⟩
  have core : NormedSpace.Core ℝ V :=
    { norm_nonneg := hn, norm_smul := hs, norm_triangle := ht, norm_eq_zero_iff := hz }
  letI : NormedAddCommGroup V := NormedAddCommGroup.ofCore core
  letI : NormedSpace ℝ V := NormedSpace.ofCore core
  exact ⟨V, inferInstance, inferInstance, LinearEquiv.refl ℝ V, fun _ => rfl⟩

theorem gauge_norm_iff : GGaugeBodySpec.gauge_norm_iff := by
  intro n K h
  constructor
  · rintro ⟨X, g, m, e, _, he⟩
    rw [← he]
    exact symmetric_image e
  intro hs
  obtain ⟨_, _, ht, hm, hp, _⟩ := gauge_body K h
  have hneg : ∀ x ∈ (K : Set (E n)), -x ∈ (K : Set (E n)) :=
    fun x hx => Set.mem_neg.mp (hs ▸ hx : x ∈ -(K : Set (E n)))
  have hsm (a : ℝ) (x : E n) : gauge K (a • x) = ‖a‖ * gauge K x := by
    rw [Real.norm_eq_abs]
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, hm a ha]
    · rw [abs_of_nonpos ha, ← hm (-a) (neg_nonneg.mpr ha), neg_smul, gauge_neg hneg]
  obtain ⟨X, g, m, e, he⟩ := norm_copy (E n) (gauge K)
    (fun x => (hp x).1) hsm ht (fun x => (hp x).2)
  refine ⟨X, g, m, e, he, ?_⟩
  ext y
  rw [e.image_eq_preimage_symm, Set.mem_preimage, mem_closedBall_zero_iff, he,
    e.apply_symm_apply]
  exact gauge_mem_body K h y

theorem gauge_dual : GGaugeBodySpec.gauge_dual.{u} := by
  intro n K h _ X g m e he
  letI : FiniteDimensional ℝ X := e.symm.finiteDimensional
  let D : E n ≃ₗ[ℝ] (X →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (E n)).toLinearEquiv.trans
      (e.toContinuousLinearEquiv.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)).toLinearEquiv
  have hd (y : E n) (x : X) : D y x = ⟪e x, y⟫ := by
    rw [real_inner_comm]
    rfl
  refine ⟨D, fun y => ⟨hd y, ?_, gauge_diamond_eq_support K h y⟩⟩
  have mem (x : X) : e x ∈ K ↔ ‖x‖ ≤ 1 := by
    rw [he, gauge_mem_body K h]
  rw [gauge_diamond_eq_support K h]
  apply le_antisymm
  · have hn : 0 ≤ bodySupport K y := by
      simpa using inner_le_bodySupport (K := K) (interior_subset h) y
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hn
    intro x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · rw [neg_le, ← map_neg, hd]
      exact inner_le_bodySupport ((mem (-x)).mpr (by rw [norm_neg, hx])) y
    · rw [hd]
      exact inner_le_bodySupport ((mem x).mpr hx.le) y
  · obtain ⟨z, hz, hz'⟩ := (support_max K y).1
    obtain ⟨x, rfl⟩ := e.surjective z
    change ⟪e x, y⟫ = bodySupport K y at hz'
    rw [← hz', ← hd]
    exact (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (D y).unit_le_opNorm x ((mem x).mp hz))

theorem realize_norm : GGaugeBodySpec.realize_norm.{u} := by
  intro X g m fd
  let n := Module.finrank ℝ X
  let e : X ≃ₗ[ℝ] E n := LinearEquiv.ofFinrankEq X (E n) (by simp [E, n])
  let T := e.toContinuousLinearEquiv
  let B := closedBall (0 : X) 1
  have hB : (0 : X) ∈ interior B :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ one_pos)
  have hc : IsCompact (e '' B) := (isCompact_closedBall _ _).image T.continuous
  have hv : Convex ℝ (e '' B) := (convex_closedBall _ _).linear_image e.toLinearMap
  have h0 : (0 : E n) ∈ interior (e '' B) := by
    change (0 : E n) ∈ interior (T.toHomeomorph '' B)
    rw [← T.toHomeomorph.image_interior]
    exact ⟨0, hB, e.map_zero⟩
  let K : ConvexBody (E n) := ⟨e '' B, hv, hc, ⟨0, interior_subset h0⟩⟩
  refine ⟨e, K, h0, symmetric_image e, rfl, fun x => ?_⟩
  change ‖x‖ = gauge (e '' closedBall 0 1) (e x)
  calc
    ‖x‖ = gauge (closedBall (0 : X) 1) x := by rw [gauge_closedBall zero_le_one, div_one]
    _ = _ := by
      rw [gauge_def', gauge_def', e.image_eq_preimage_symm]
      simp only [Set.mem_preimage, map_smul, e.symm_apply_apply]

end A056.Geometry
