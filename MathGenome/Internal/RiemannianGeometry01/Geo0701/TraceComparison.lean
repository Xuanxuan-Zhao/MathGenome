import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TraceComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarDensityComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators Topology
open Set Filter
open SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.MetricData P202.JacobiMatrixData P202.RicciData P202.PolarComparisonData
open P202.ConstantCurvaturePolarData
open P202.Geometry.PolarDensityComparison

namespace Geo0701.TraceComparison

universe u

theorem traceComparison_conditional : Specs.Geo0701.TraceComparison.traceComparisonType.{u} := by
  intro n M _ S hn g C hC R hR I q hq D k t ht hsegment hunit hD hinv hRic
  have ht' : t ∈ comparisonInterval k := ht
  have htpos : 0 < t := ht'.1
  have h0 : 0 ∈ I.carrier := hsegment ⟨le_rfl, htpos.le⟩
  let m : ℝ := (n - 1 : ℕ)
  have hm : 0 < m := Nat.cast_pos.mpr (by omega)
  have htr (r : ℝ) (hr : r ∈ Ioc 0 t) :
      HasDerivAt (fun a => LinearMap.trace ℝ (Euclidean (n - 1)) (riccati D a).toLinearMap)
        (-(LinearMap.trace ℝ (Euclidean (n - 1))
          (riccati D r * riccati D r).toLinearMap) - ricci R (q r).1 (q r).2 (q r).2) r := by
    have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
    have hrI := hsegment hr'
    have hcurv : LinearMap.trace ℝ (Euclidean (n - 1)) (D.curvature r).toLinearMap =
        ricci R (q r).1 (q r).2 (q r).2 := by
      let : AddCommGroup (TangentSpace S (q r).1) := Module.addCommMonoidToAddCommGroup ℝ
      let := SmoothManifolds.ConstantRankBundles.finite_fiber
        (P202.ConnectionData.tangentBundle S) (q r).1
      let K : TangentSpace S (q r).1 →ₗ[ℝ] TangentSpace S (q r).1 :=
        { toFun := fun w => R.val (q r).1 w (q r).2 (q r).2
          map_add' := by intros; simp only [map_add, LinearMap.add_apply]
          map_smul' := by
            intros
            simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
      have hKT : K (q r).2 = 0 := by
        by_contra hne
        exact (ne_of_gt (g.positive (q r).1 (K (q r).2) hne))
          (P202.Geometry.CurvatureAlgebra.form_self_first C g R hR
            (q r).1 (q r).2 (q r).2 (K (q r).2))
      exact (trace_normal (pairing g (q r).1) (q r).2 (hunit r hr') (D.frame r)
        (hD r hr').1 (hD r hr').2 K (D.curvature r).toLinearMap hKT
        (fun x => (D.curvature_eq r hrI x).symm)).symm
    have hd := P202.Geometry.JacobiMatrix.riccati_derivative_of_bijective D r hrI (hinv r hr)
    have htrace := (operatorTrace (n - 1)).hasFDerivAt.comp_hasDerivAt r hd
    simpa only [Function.comp_apply, map_neg, map_add, operatorTrace_apply, hcurv,
      neg_add, sub_eq_add_neg] using! htrace
  refine ⟨htr, ?_⟩
  have hmean (r : ℝ) (hr : r ∈ Ioc 0 t) :
      ∃ a, HasDerivAt (meanTrace D) a r ∧ a + meanTrace D r ^ 2 + k ≤ 0 := by
    have hr' : r ∈ Icc 0 t := ⟨hr.1.le, hr.2⟩
    have hrI := hsegment hr'
    have hsym (x y : Euclidean (n - 1)) :
        (∑ i, riccati D r x i * y i) = ∑ i, x i * riccati D r y i := by
      simpa only [(hD r hr').1] using
        P202.Geometry.JacobiMatrix.riccati_self_adjoint_of_bijective
          g C hC R hR I q hq h0 D r hrI (hinv r hr) x y
    have hsq := trace_square_of_self_adjoint (riccati D r) hsym
    have hbound := mul_le_mul_of_nonneg_left (hRic r hr') hm.le
    refine ⟨_, (htr r hr).div_const m, ?_⟩
    change (-(LinearMap.trace ℝ (Euclidean (n - 1))
      (riccati D r * riccati D r).toLinearMap) - ricci R (q r).1 (q r).2 (q r).2) / m +
      (LinearMap.trace ℝ (Euclidean (n - 1)) (riccati D r).toLinearMap / m)^2 + k ≤ 0
    change m * (m * k) ≤ m * ricci R (q r).1 (q r).2 (q r).2 at hbound
    change _ ≤ m * _ at hsq
    have he (a b d : ℝ) : (-b - d) / m + (a / m)^2 + k =
        (a^2 - m * b - m * d + k * m^2) / m^2 := by
      field_simp [hm.ne']
      ring
    rw [he]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg m)
    nlinarith only [hsq, hbound]
  have hevent : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 t := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds htpos)] with r hr hrt
    exact ⟨hr, hrt.le⟩
  have hsp (r : ℝ) (hr : r ∈ Ioc 0 t) : 0 < s k r :=
    model_positive (show r ∈ comparisonInterval k from
      ⟨hr.1, fun hk => hr.2.trans_lt (ht'.2 hk)⟩)
  have hs0 : Tendsto (s k) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [P202.Geometry.ConstantCurvaturePolar.s_zero] using
      (P202.Geometry.ConstantCurvaturePolar.s_derivative k 0).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hc0 : Tendsto (c k) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [P202.Geometry.ConstantCurvaturePolar.c_zero] using
      (P202.Geometry.ConstantCurvaturePolar.c_derivative k 0).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hcomp := singular_riccati (convex_Ioc (0 : ℝ) t) hevent (fun _ hr => hr.1)
    k (s k) (c k) (meanTrace D)
    (fun r _ => P202.Geometry.ConstantCurvaturePolar.s_derivative k r)
    (fun r _ => P202.Geometry.ConstantCurvaturePolar.c_derivative k r)
    hmean hsp hs0 hc0 (model_normalization k) (trace_riccati_initial D h0 hn)
    t ⟨htpos, le_rfl⟩
  simpa only [mul_comm (c k t / s k t) m] using! (div_le_iff₀ hm).mp hcomp

end Geo0701.TraceComparison

universe v8_closure_9b017eccec9a5089_u0
theorem _root_.«Geo0701».«TraceComparison».«traceComparison» : _root_.«Specs».«Geo0701».«TraceComparison».«traceComparisonType».{v8_closure_9b017eccec9a5089_u0} :=
  @_root_.«Geo0701».«TraceComparison».«traceComparison_conditional».{v8_closure_9b017eccec9a5089_u0}
