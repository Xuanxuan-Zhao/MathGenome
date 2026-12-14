import MathGenome.Internal.RiemannianGeometry01.Geo0701.RadialData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ShapeAsymptotics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeDensity
import Mathlib.Analysis.Normed.Ring.Units

set_option autoImplicit false

open scoped Topology
open Filter Set Asymptotics
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.CurvatureData P202.GeodesicData
  P202.JacobiMatrixData

namespace Geo0701.ShapeAsymptotics

universe u

private theorem inv_smul_bigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {k : ℕ} (h : f =O[𝓝[>] (0 : ℝ)] (fun t => t ^ (k + 1))) :
    (fun t => t⁻¹ • f t) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ k) := by
  apply ((isBigO_refl (fun t : ℝ => t⁻¹) _).smul h).congr'
    (EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [smul_eq_mul, pow_succ', ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]

private theorem inverse_smul_of_isUnit {A : Type*} [Ring A] [Algebra ℝ A]
    {t : ℝ} (ht : t ≠ 0) {U : A} (hU : IsUnit U) :
    Ring.inverse (t • U) = t⁻¹ • Ring.inverse U := by
  have hA : IsUnit (t • U) := by
    rw [Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr ht).map (algebraMap ℝ A)).mul hU
  have hprod : (t⁻¹ • Ring.inverse U) * (t • U) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ ht, one_smul,
      Ring.inverse_mul_cancel U hU]
  simpa only [one_mul] using ((Ring.eq_mul_inverse_iff_mul_eq _ 1 _ hA).2 hprod).symm

theorem nearZero : Geo0701Specs.ShapeAsymptotics.nearZeroType.{u} := by
  intro n M _ S g C R F p v h0 D
  let I := F.interval ⟨p, v.val⟩
  let q := F.curve ⟨p, v.val⟩
  have h0I : 0 ∈ I.carrier := h0
  obtain ⟨hA, hB⟩ := P202.Geometry.JacobiMatrix.near_zero S C R I q h0I D
  refine ⟨hA.mono nhdsWithin_le_nhds, hB.mono nhdsWithin_le_nhds, ?_,
    P202.Geometry.PolarVolumeDensity.system_normalization S C R I q h0I D⟩
  let U : ℝ → Operator (n - 1) := fun t => t⁻¹ • D.A t
  have hU : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [U, zero_add, D.initial_A, D.initial_B, sub_zero] using
      (D.derivatives 0 h0I).1.tendsto_slope_zero_right
  have hU_unit : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (U t) :=
    hU.eventually (Units.nhds (1 : (Operator (n - 1))ˣ))
  have hU_inv :
      (fun t => Ring.inverse (U t)) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    ((NormedRing.inverse_continuousAt (1 : (Operator (n - 1))ˣ)).tendsto.comp
      hU).isBigO_one ℝ
  have hU_err :
      (fun t => U t - 1) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2) := by
    apply (inv_smul_bigO (k := 2) (hA.mono nhdsWithin_le_nhds)).congr' _
      EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
    change t⁻¹ • (D.A t - t • (1 : Operator (n - 1))) = t⁻¹ • D.A t - 1
    rw [smul_sub, inv_smul_smul₀ (ne_of_gt ht)]
  have hdiff :
      (fun t => D.B t - U t) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ 2) :=
    ((hB.mono nhdsWithin_le_nhds).sub hU_err).congr_left
      (fun t => sub_sub_sub_cancel_right (D.B t) (U t) 1)
  have herr :
      (fun t => (D.B t - U t) * Ring.inverse (U t)) =O[𝓝[>] (0 : ℝ)]
        (fun t => t ^ 2) := by
    simpa only [mul_one] using hdiff.mul hU_inv
  have hshape := inv_smul_bigO (k := 1) herr
  apply hshape.congr' _ (Eventually.of_forall (fun t => pow_one t))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hU_unit]
    with t ht hUt
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hAU : t • U t = D.A t := smul_inv_smul₀ ht0 _
  have hInv : Ring.inverse (D.A t) = t⁻¹ • Ring.inverse (U t) :=
    hAU ▸ inverse_smul_of_isUnit ht0 hUt
  change _ = D.B t * Ring.inverse (D.A t) - _
  rw [hInv, mul_smul_comm, sub_mul, Ring.mul_inverse_cancel _ hUt, smul_sub]

end Geo0701.ShapeAsymptotics
