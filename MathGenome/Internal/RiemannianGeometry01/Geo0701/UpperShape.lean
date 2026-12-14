import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UpperShape
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarDensityComparison

import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Topology
open Set Filter
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.CutTimeData P202.JacobiMatrixData
open P202.Geometry
open Specs.Geo0701

namespace Geo0701.UpperShape

universe u

private noncomputable def quadraticEvaluation {r : ℕ} (z : Euclidean r) :
    Operator r →L[ℝ] ℝ :=
  ∑ i : Fin r, z i • ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.apply ℝ (Euclidean r) z))

private theorem quadraticEvaluation_apply {r : ℕ} (z : Euclidean r) (L : Operator r) :
    quadraticEvaluation z L = ∑ i, L z i * z i := by
  simp [quadraticEvaluation, mul_comm]

private theorem independent_of_unit_normal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X T : V) (l : V →ₗ[ℝ] ℝ) (hX : X ≠ 0) (hXT : l X = 0) (hu : l T = 1) :
    LinearIndependent ℝ ![X, T] := by
  refine linearIndependent_fin2.mpr ⟨?_, ?_⟩
  · change T ≠ 0
    intro h
    simp [h] at hu
  · change ∀ c : ℝ, c • T ≠ X
    intro c h
    have hc := congrArg l h
    rw [map_smul, smul_eq_mul, hu, mul_one, hXT] at hc
    exact hX (by simpa [hc] using h.symm)

theorem shapeOperator_le_conditional
    (hs_zero : ModelIdentities.s_zeroType)
    (hderiv_zero : ModelIdentities.deriv_s_zeroType)
    (hs_deriv : ModelIdentities.hasDerivAt_sType)
    (hc_deriv : ModelIdentities.hasDerivAt_deriv_sType)
    (hs_pos : ModelIdentities.s_posType)
    (hs_norm : ModelIdentities.s_div_tendstoType) :
    Specs.Geo0701.UpperShape.shapeOperator_leType.{u} := by
  classical
  intro n M _ S g _ C hC R hR F hF p v D hframe k t ht hseg hbij hcurv z
  by_cases hz : z = 0
  · simp [hz]
  let I := F.interval ⟨p, v.val⟩
  let q := F.curve ⟨p, v.val⟩
  have hq : IsGeodesicOn S C I.carrier q := (hF ⟨p, v.val⟩).2.2.1
  have h0 : 0 ∈ I.carrier := (hF ⟨p, v.val⟩).1
  have ht_pos : 0 < t := ht.1
  have haI (a : ℝ) (ha : a ∈ Ioc 0 t) : a ∈ I.carrier :=
    hseg ⟨ha.1.le, ha.2⟩
  let d : ℝ := ∑ i, z i ^ 2
  have hd : 0 < d := by
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (z j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  let Q := quadraticEvaluation z
  let U := riccati D
  let θ : ℝ → ℝ := fun a => Q (U a) / d
  have hθ (a : ℝ) (ha : a ∈ Ioc 0 t) :
      ∃ b, HasDerivAt θ b a ∧ b + θ a ^ 2 + k ≤ 0 := by
    have hai := haI a ha
    have hu : pairing g (q a).1 (q a).2 (q a).2 = 1 := by
      have hi : tangentNorm g (q 0).1 (q 0).2 = 1 := by
        dsimp only [q]
        rw [(hF ⟨p, v.val⟩).2.1]
        exact v.property
      rw [← SmoothMetrics.tangentNorm_sq,
        GeodesicIVP.speed_is_constant g C hC I q hq hai h0, hi, one_pow]
    let X := D.frame a z
    have hXT : pairing g (q a).1 X (q a).2 = 0 :=
      (hframe.2 a hai X).mp ⟨z, rfl⟩
    have hX : X ≠ 0 := by
      intro h
      apply hz
      exact D.frame_injective a hai (h.trans (map_zero _).symm)
    have hplane : LinearIndependent ℝ ![X, (q a).2] :=
      independent_of_unit_normal X (q a).2 ((pairing g (q a).1).flip (q a).2) hX hXT hu
    have hRadial := hcurv a ⟨ha.1.le, ha.2⟩ X hplane
    have hXX : pairing g (q a).1 X X = d := by
      simpa only [d, pow_two] using hframe.1 a hai z z
    have hRquad : k ≤ Q (D.curvature a) / d := by
      change k ≤ curvatureForm g R (q a).1 X (q a).2 (q a).2 X /
        (pairing g (q a).1 X X * pairing g (q a).1 (q a).2 (q a).2 -
          pairing g (q a).1 X (q a).2 ^ 2) at hRadial
      rw [hXX, hu, mul_one, hXT, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
        curvatureForm, ← D.curvature_eq a hai z, hframe.1 a hai] at hRadial
      simpa only [Q, quadraticEvaluation_apply] using hRadial
    have hself := JacobiMatrix.riccati_self_adjoint_of_bijective
      g C hC R hR I q hq h0 D a hai (hbij a ha) (U a z) z
    have hUquad : Q (U a * U a) = ∑ i, (U a z i) ^ 2 := by
      rw [show Q (U a * U a) = ∑ i, U a (U a z) i * z i from
        quadraticEvaluation_apply z _]
      change pairing g (F.curve ⟨p, v.val⟩ a).1 (D.frame a (U a (U a z))) (D.frame a z) =
        pairing g (F.curve ⟨p, v.val⟩ a).1 (D.frame a (U a z)) (D.frame a (U a z)) at hself
      simpa only [hframe.1 a hai, pow_two] using hself
    have hCS : θ a ^ 2 ≤ Q (U a * U a) / d := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U a z) z
      have h' : Q (U a) ^ 2 / d ≤ Q (U a * U a) :=
        (div_le_iff₀ hd).2 (by
          rw [hUquad]
          simpa only [Q, quadraticEvaluation_apply, d] using h)
      rw [show θ a ^ 2 = Q (U a) ^ 2 / d / d by
        dsimp [θ]
        rw [div_pow, div_div, pow_two d]]
      exact div_le_div_of_nonneg_right h' hd.le
    have hU := JacobiMatrix.riccati_derivative_of_bijective D a hai (hbij a ha)
    refine ⟨-(Q (U a * U a) / d + Q (D.curvature a) / d), ?_, by linarith⟩
    simpa only [Function.comp_def, map_neg, map_add, neg_div, add_div] using
      (Q.hasFDerivAt.comp_hasDerivAt a hU).div_const d
  have hθ0 : Tendsto (fun a => a * θ a) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (Q.continuous.tendsto 1).comp (PolarDensityComparison.normalized_riccati_limit D h0)
    have hone : Q 1 = d := by
      simp only [Q, quadraticEvaluation_apply, one_apply_eq_self, d, pow_two]
    rw [hone] at h
    simpa only [Function.comp_def, map_smul, smul_eq_mul, div_self hd.ne', θ, mul_div_assoc] using
      h.div_const d
  let s := ModelFunctions.sValue k
  let c := ModelFunctions.companionValue k
  have hc : deriv s = c := funext fun a => (hs_deriv k a).deriv
  have hs0 : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [hs_zero k] using
      (hs_deriv k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc0 : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← hc]
    simpa only [hderiv_zero k] using
      (hc_deriv k 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioc 0 t := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds ht_pos)] with a ha hat
    exact ⟨ha, hat.le⟩
  have hsp (a : ℝ) (ha : a ∈ Ioc 0 t) : 0 < s a :=
    hs_pos ⟨ha.1, fun hk => ha.2.trans_lt (ht.2 hk)⟩
  have hcomp := PolarDensityComparison.singular_riccati (convex_Ioc (0 : ℝ) t)
    hnear (fun _ ha => ha.1) k s c θ (fun a _ => hs_deriv k a)
    (fun a _ => hc ▸ hc_deriv k a) hθ hsp hs0 hc0 (hs_norm k) hθ0
    t ⟨ht_pos, le_rfl⟩
  apply (div_le_iff₀ hd).mp
  change (∑ i, U t z i * z i) / d ≤ c t / s t
  simpa only [θ, Q, quadraticEvaluation_apply] using hcomp

end Geo0701.UpperShape

universe v8_closure_6c3d441f2547cc82_u0
theorem _root_.«Geo0701».«UpperShape».«shapeOperator_le» : _root_.«Specs».«Geo0701».«UpperShape».«shapeOperator_leType».{v8_closure_6c3d441f2547cc82_u0} :=
  @_root_.«Geo0701».«UpperShape».«shapeOperator_le_conditional».{v8_closure_6c3d441f2547cc82_u0} (@_root_.«Geo0701».«ModelIdentities».«s_zero») (@_root_.«Geo0701».«ModelIdentities».«deriv_s_zero») (@_root_.«Geo0701».«ModelIdentities».«hasDerivAt_s») (@_root_.«Geo0701».«ModelIdentities».«hasDerivAt_deriv_s») (@_root_.«Geo0701».«ModelIdentities».«s_pos») (@_root_.«Geo0701».«ModelIdentities».«s_div_tendsto»)
