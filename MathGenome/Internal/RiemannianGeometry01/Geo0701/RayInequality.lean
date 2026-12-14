import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RayInequality
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TraceComparison
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutCriterion
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarDensityComparison
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0401
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TraceComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ContDiff ENNReal Topology Interval
open Set Filter MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.CompletenessData P202.RicciData P202.CutTimeData
  P202.JacobiMatrixData
open P202.Geometry
open Geo0701Specs.RadialData (radialDensity)
open Specs.Geo0701.RayInequality (rayInequalityType)

namespace Geo0701.RayInequality

universe u

private theorem contDiff_det_curve {m : ℕ} {A B : ℝ → Operator m}
    (hA : ∀ t, HasDerivAt A (B t) t) (hB : Continuous B) :
    ContDiff ℝ 1 (fun t => LinearMap.det (A t).toLinearMap) := by
  classical
  have hAc : ContDiff ℝ 1 A := by
    rw [contDiff_one_iff_deriv, show deriv A = B from funext fun t => (hA t).deriv]
    exact ⟨fun t => (hA t).differentiableAt, hB⟩
  simp only [← LinearMap.det_toMatrix', Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  apply ContDiff.const_smul
  apply contDiff_prod
  intro i _
  let entry : Operator m →ₗ[ℝ] ℝ :=
    { toFun := fun U => LinearMap.toMatrix' U.toLinearMap (σ i) i
      map_add' := by simp
      map_smul' := by simp }
  exact (entry.toContinuousLinearMap.contDiff.comp hAc)

private theorem intervalIntegrable_congr_interior {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (h : EqOn f g (Ioo a b)) :
    IntervalIntegrable f volume a b ↔ IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab,
    intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  exact integrable_congr ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h))

private theorem cotangent_product_extension {T k : ℝ}
    (hmodel : ∀ t ∈ Ioc 0 T, t ∈ ModelFunctions.comparisonInterval k)
    {d : ℝ → ℝ} (hd : Differentiable ℝ d) (hd0 : d 0 = 0) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 T) ∧
      EqOn f (fun t => Specs.Geo0701.ModelFunctions.comparisonCotangentValue k t * d t)
        (Ioo 0 T) := by
  let s := ModelFunctions.s k
  let c := ModelFunctions.companion k
  have hs0 : s 0 = 0 := ModelIdentities.s_zero k
  have hsd : Differentiable ℝ s := (ModelIdentities.contDiff_s k).differentiable (by simp)
  have hsl : ∀ t ∈ Icc 0 T, dslope s 0 t ≠ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [s, ModelIdentities.deriv_s_zero]
    · rw [dslope_of_ne s ht0.ne', slope_def_field, hs0, sub_zero, sub_zero]
      exact div_ne_zero (ModelIdentities.s_pos (hmodel t ⟨ht0, ht.2⟩)).ne' ht0.ne'
  refine ⟨fun t => c t * (dslope d 0 t / dslope s 0 t), ?_, ?_⟩
  · have hc : Continuous c := by
      have he : c = deriv s := funext fun t => (ModelIdentities.hasDerivAt_s k t).deriv.symm
      rw [he]
      exact (ModelIdentities.contDiff_s k).continuous_deriv (by simp)
    have hds : Continuous (dslope d 0) := by
      rw [← continuousOn_univ, continuousOn_dslope (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 0)]
      exact ⟨hd.continuous.continuousOn, hd 0⟩
    have hss : Continuous (dslope s 0) := by
      rw [← continuousOn_univ, continuousOn_dslope (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 0)]
      exact ⟨hsd.continuous.continuousOn, hsd 0⟩
    exact hc.continuousOn.mul (hds.continuousOn.div hss.continuousOn hsl)
  · intro t ht
    change c t * (dslope d 0 t / dslope s 0 t) = c t / s t * d t
    rw [dslope_of_ne d ht.1.ne', dslope_of_ne s ht.1.ne', slope_def_field, hd0,
      slope_def_field, hs0]
    simp only [sub_zero]
    field_simp [(ModelIdentities.s_pos (hmodel t ⟨ht.1, ht.2.le⟩)).ne', ht.1.ne']

private theorem integrate_ray {T L m : ℝ} (hT : 0 < T) (hTL : T ≤ L)
    {ψ j d f : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 L))
    (hψpos : ∀ t ∈ Icc 0 L, 0 ≤ ψ t) (hd : ContDiff ℝ 1 d)
    (hd0 : d 0 = 0) (hdT : 0 ≤ d T) (hf : ContinuousOn f (Icc 0 T))
    (hj : EqOn j d (Ioo 0 T)) {c : ℝ → ℝ}
    (hcf : EqOn f (fun t => c t * d t) (Ioo 0 T))
    (hcomp : ∀ t ∈ Ioo 0 T, deriv d t ≤ m * f t) :
    IntervalIntegrable (fun t => deriv ψ t * j t) volume 0 T ∧
    IntervalIntegrable (fun t => ψ t * c t * j t) volume 0 T ∧
    -(∫ t in 0..T, deriv ψ t * j t) ≤ m * ∫ t in 0..T, ψ t * c t * j t := by
  let ψ' := derivWithin ψ (Icc 0 L)
  have hL : 0 < L := hT.trans_le hTL
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 L := Icc_subset_Icc_right hTL
  have hψc := hψ.continuousOn.mono hsub
  have hψ'c : ContinuousOn ψ' (Icc 0 T) :=
    (hψ.continuousOn_derivWithin (uniqueDiffOn_Icc hL) (by simp)).mono hsub
  have hψ'd : ∀ t ∈ Ioo 0 T, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hn : Icc (0 : ℝ) L ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans_le hTL)
    exact ((hψ.differentiableOn (by simp) t (mem_of_mem_nhds hn)).hasDerivWithinAt).hasDerivAt hn
  have hleft : EqOn (fun t => deriv ψ t * j t) (fun t => d t * ψ' t) (Ioo 0 T) := by
    intro t ht
    dsimp
    rw [hj ht, (hψ'd t ht).deriv, mul_comm]
  have hright : EqOn (fun t => ψ t * c t * j t) (fun t => ψ t * f t) (Ioo 0 T) := by
    intro t ht
    dsimp
    rw [hj ht, hcf ht, mul_assoc]
  have hint {f' : ℝ → ℝ} (h : ContinuousOn f' (Icc 0 T)) :
      IntervalIntegrable f' volume 0 T :=
    (show ContinuousOn f' [[0, T]] by rwa [uIcc_of_le hT.le]).intervalIntegrable
  have hdc := hd.continuous.continuousOn (s := Icc 0 T)
  have hd'c := (hd.continuous_deriv le_rfl).continuousOn (s := Icc 0 T)
  refine ⟨(intervalIntegrable_congr_interior hT.le hleft).2 (hint (hdc.mul hψ'c)),
    (intervalIntegrable_congr_interior hT.le hright).2 (hint (hψc.mul hf)), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hT.le hleft,
    intervalIntegral.integral_congr_Ioo_of_le hT.le hright, ← intervalIntegral.integral_const_mul]
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := d) (v := ψ) (u' := deriv d) (v' := ψ')
    (by rwa [uIcc_of_le hT.le]) (by rwa [uIcc_of_le hT.le])
    (fun t _ => (hd.differentiable (by simp) t).hasDerivAt)
    (by rwa [min_eq_left hT.le, max_eq_right hT.le])
    (hint hd'c) (hint hψ'c)
  rw [hparts, hd0, zero_mul, sub_zero]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hT.le
    (hint (hd'c.mul hψc)) (hint (continuousOn_const.mul (hψc.mul hf)))
    (fun t (ht : t ∈ Ioo 0 T) => by
      dsimp
      rw [mul_comm (deriv d t), mul_left_comm m]
      exact mul_le_mul_of_nonneg_left (hcomp t ht) (hψpos t (hsub (Ioo_subset_Icc_self ht))))
  change (∫ t in 0..T, deriv d t * ψ t) ≤ ∫ t in 0..T, m * (ψ t * f t) at hmono
  have hterm := mul_nonneg hdT (hψpos T ⟨hT.le, hTL⟩)
  linarith

theorem rayInequality_conditional
    (normalSystem : Geo0701Specs.C0401.normalSystemType.{u})
    (density : Geo0701Specs.C0401.densityType.{u})
    (completeCutTime : Geo0701Specs.C0401.completeCutTimeType.{u})
    (traceComparison : Specs.Geo0701.TraceComparison.traceComparisonType.{u}) :
    rayInequalityType.{u} := by
  intro n M _ _ S g hn hc C hC R hR F hF k hRic p v L hL hLb ψ hψ hψpos
  let cap := min (ENNReal.ofReal L) (cutTime g F p v)
  let T := cap.toReal
  let j := radialDensity g F p v
  let c := Specs.Geo0701.ModelFunctions.comparisonCotangentValue k
  change IntervalIntegrable (fun t => deriv ψ t * j t) volume 0 T ∧
    IntervalIntegrable (fun t => ψ t * c t * j t) volume 0 T ∧
    -(∫ t in 0..T, deriv ψ t * j t) ≤
      ((n - 1 : ℕ) : ℝ) * ∫ t in 0..T, ψ t * c t * j t
  have hcap : cap ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left ..)
  have hcapT : ENNReal.ofReal T = cap := ENNReal.ofReal_toReal hcap
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hTL : T ≤ L := by
    have ht : ENNReal.ofReal T ≤ ENNReal.ofReal L := hcapT ▸ min_le_left ..
    exact (ENNReal.ofReal_le_ofReal_iff hL.le).1 ht
  rcases hT0.eq_or_lt with hT | hT
  · simp [← hT]
  have hcut (t : ℝ) (ht : t ∈ Ioo 0 T) : ENNReal.ofReal t < cutTime g F p v := by
    have ht' := (ENNReal.ofReal_lt_ofReal_iff hT).2 ht.2
    rw [hcapT] at ht'
    exact ht'.trans_le (min_le_right ..)
  have hmodel (t : ℝ) (ht : t ∈ Ioc 0 T) : t ∈ ModelFunctions.comparisonInterval k :=
    (ModelFunctions.mem_comparisonInterval k t).2
      ⟨ht.1, (ENNReal.ofReal_le_ofReal (ht.2.trans hTL)).trans_lt hLb⟩
  let z : Phase S := ⟨p, v.val⟩
  let I := F.interval z
  let q := F.curve z
  have hmem (t : ℝ) : t ∈ I.carrier := by
    have he := MetricGeodesicCompleteness.metric_complete_geodesically_complete S g C hC hc
      z I q (hF z)
    rw [he]
    exact mem_univ t
  have hq : IsGeodesicOn S C I.carrier q := (hF z).2.2.1
  have hunit (t : ℝ) : pairing g (q t).1 (q t).2 (q t).2 = 1 := by
    have hi : tangentNorm g (q 0).1 (q 0).2 = 1 := by
      change tangentNorm g (F.curve z 0).1 (F.curve z 0).2 = 1
      rw [(hF z).2.1]
      exact v.property
    rw [← SmoothMetrics.tangentNorm_sq,
      GeodesicIVP.speed_is_constant g C hC I q hq (hmem t) (hmem 0), hi, one_pow]
  obtain ⟨D, hD⟩ := normalSystem g C hC R hR F hF p v
  have htime := completeCutTime g hc C hC F hF p v
  have hbij (t : ℝ) (ht : t ∈ Ioo 0 T) : Function.Bijective (D.A t) := by
    obtain ⟨_, _, htI, hnc⟩ := CutCriterion.interior_unique_nonconjugate S g
      (by omega) hc C hC R hR F hF p v t ht.1 (hcut t ht)
    exact JacobiMatrix.invertible S g C hC R hR I q hq (hmem 0) D t ht.1 htI hnc
  let d := fun t => LinearMap.det (D.A t).toLinearMap
  have hd : ContDiff ℝ 1 d := contDiff_det_curve (fun t => (D.derivatives t (hmem t)).1)
    (continuous_iff_continuousAt.2 fun t => (D.derivatives t (hmem t)).2.continuousAt)
  have hd0 : d 0 = 0 := by
    have hm : 0 < n - 1 := by omega
    let : Nonempty (Fin (n - 1)) := Fin.pos_iff_nonempty.mp hm
    simp [d, D.initial_A, ← LinearMap.det_toMatrix']
  have hjpos (t : ℝ) (ht : t ∈ Ioo 0 T) : j t = d t ∧ 0 < j t := by
    have h := density g C hC R hR F hF p v D hD t ht.1 (htime ▸ hcut t ht)
    exact ⟨h.1, h.2.1⟩
  have hdT : 0 ≤ d T := by
    have hclosed : IsClosed (d ⁻¹' Ici 0) := isClosed_Ici.preimage hd.continuous
    have hsub : Ioo 0 T ⊆ d ⁻¹' Ici 0 := fun t ht => ((hjpos t ht).1 ▸ (hjpos t ht).2).le
    have hmemT : T ∈ closure (Ioo 0 T) := by
      rw [closure_Ioo hT.ne]
      exact ⟨hT.le, le_rfl⟩
    exact hclosed.closure_subset_iff.2 hsub hmemT
  obtain ⟨f, hf, hcf⟩ := cotangent_product_extension hmodel
    (hd.differentiable (by simp)) hd0
  refine integrate_ray hT hTL hψ hψpos hd hd0 hdT hf (fun t ht => (hjpos t ht).1) hcf ?_
  intro t ht
  have htrace := (traceComparison hn g C hC R hR I q hq D k t
    (hmodel t ⟨ht.1, ht.2.le⟩) (fun r _ => hmem r) (fun r _ => hunit r)
    (fun r _ => ⟨hD.1 r (hmem r), hD.2 r (hmem r)⟩)
    (fun r hr => hbij r ⟨hr.1, hr.2.trans_lt ht.2⟩)
    (fun r _ => by simpa only [hunit r, mul_one] using hRic (q r).1 (q r).2)).2
  have hdpos : 0 < d t := (hjpos t ht).1 ▸ (hjpos t ht).2
  have hdd := PolarDensityComparison.determinant_derivative D t (hmem t) (hbij t ht) hdpos
  rw [hdd.deriv, hcf ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right htrace hdpos.le

end Geo0701.RayInequality

universe v8_closure_1b793e435e03e280_u0
theorem _root_.«Geo0701».«RayInequality».«rayInequality» : _root_.«Specs».«Geo0701».«RayInequality».«rayInequalityType».{v8_closure_1b793e435e03e280_u0} :=
  @_root_.«Geo0701».«RayInequality».«rayInequality_conditional».{v8_closure_1b793e435e03e280_u0} (@_root_.«Geo0701».«C0401».«normalSystem».{v8_closure_1b793e435e03e280_u0}) (@_root_.«Geo0701».«C0401».«density».{v8_closure_1b793e435e03e280_u0}) (@_root_.«Geo0701».«C0401».«completeCutTime».{v8_closure_1b793e435e03e280_u0}) (@_root_.«Geo0701».«TraceComparison».«traceComparison».{v8_closure_1b793e435e03e280_u0})
