import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RegularPolarChart
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PointwiseInjectivity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PointwiseInjectivity
set_option autoImplicit false

namespace Geo0701.RegularPolarChart

open Set Filter
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CompleteExponentialData P202.ExponentialData
  P202.ExponentialJacobiData P202.CutTimeData P202.CutCriterionData P202.PolarIntegrationData
open P202.Geometry
open Specs.Geo0701.RegularExp
open scoped Topology

universe u

private theorem change_normal_coordinates
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {F : CurveFamily (Phase S)} {p : M} {r : ℝ}
    {E₀ : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {c : ModelChart n .euclidean M}
    (hc : IsNormalChart g F p E₀ r c) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) :
    ∃ d : ModelChart n .euclidean M, IsNormalChart g F p E r d ∧ d.source = c.source := by
  obtain ⟨hr, hcm, hp, hc0, hct, hce⟩ := hc
  let A := (E₀.symm.trans E).toContinuousLinearEquiv
  let U : ModelSpace n .euclidean ≃ₜ Euclidean n := Homeomorph.Set.univ _
  let H := (U.trans A.toHomeomorph).trans U.symm
  let d := c.trans H.toOpenPartialHomeomorph
  have hdval (q : M) : (d q).val = A (c q).val := rfl
  have hcoord (x : ModelSpace n .euclidean) :
      E₀.symm (H.symm x).val = E.symm x.val := by
    change E₀.symm (E₀ (E.symm x.val)) = E.symm x.val
    rw [LinearEquiv.symm_apply_apply]
  have hds : d.source = c.source := by
    simp [d]
  have hdt : d.target = {x | tangentNorm g p (E.symm x.val) < r} := by
    rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter, hct]
    ext x
    exact iff_of_eq (congrArg (fun w => tangentNorm g p w < r) (hcoord x))
  have hdm : d ∈ S.smoothStructure.val := by
    have hh : d ∈ maximalExtension (⊤ : ℕ∞) S.smoothStructure.val := by
      intro e he
      apply SmoothManifolds.contDiffCompatible_of_germs
      · intro q hqd hqe
        have hqc : q ∈ c.source := hds ▸ hqd
        obtain ⟨V, hV, hqV, f, hf, hfg⟩ := SmoothManifolds.chartContDiffAt_of_compatible
          (S.smoothStructure.property.1.2 c hcm e he) hqc hqe
        refine ⟨A.symm ⁻¹' V, hV.preimage A.symm.continuous, ?_,
          f ∘ A.symm, hf.comp A.symm.contDiff.contDiffOn (mapsTo_preimage _ _), ?_⟩
        · change A.symm (d q).val ∈ V
          rw [hdval, A.symm_apply_apply]
          exact hqV
        · filter_upwards [hfg] with y hy
          change f (A.symm (d y).val) = (e (id y)).val
          rw [hdval, A.symm_apply_apply]
          exact hy
      · intro q hqe hqd
        have hqc : q ∈ c.source := hds ▸ hqd
        obtain ⟨V, hV, hqV, f, hf, hfg⟩ := SmoothManifolds.chartContDiffAt_of_compatible
          (S.smoothStructure.property.1.2 e he c hcm) hqe hqc
        refine ⟨V, hV, hqV, A ∘ f, A.contDiff.comp_contDiffOn hf, ?_⟩
        filter_upwards [hfg] with y hy
        exact (congrArg A hy).trans (hdval (id y)).symm
    have heq := S.smoothStructure.property.2
      (maximalExtension (⊤ : ℕ∞) S.smoothStructure.val)
      (SmoothManifolds.maximalExtension_isContDiffAtlas S.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension S.smoothStructure.property.1)
    rwa [heq] at hh
  refine ⟨d, ⟨hr, hdm, hds.symm ▸ hp, ?_, hdt, ?_⟩, hds⟩
  · rw [hdval, hc0, map_zero]
  · intro x hx
    have h := hce (H.symm x) (by rwa [hcoord])
    rw [hcoord] at h
    exact h

theorem normal_chart_of_le_cut_time_conditional
    (hpointwise : Specs.Geo0701.PointwiseInjectivity.diffeoBallIffLeCutTime.{u}) :
    Specs.Geo0701.RegularPolarChart.normalChartOfLeCutTime.{u} := by
  intro n M _ _ S g hn hc C hC F hF p r hr hcut
  have hn' : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hrad : ∀ w ∈ fiberBall g p r,
      lengthDistance g p (fiberExponential F p w) = tangentNorm g p w := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      rw [(ExponentialNormalCoordinates.zero_section_at C F hF p).2,
        CompleteExponentialMinimizers.lengthDistance_self, SmoothMetrics.tangentNorm_zero]
    let t := tangentNorm g p w
    have ht : 0 < t := lt_of_le_of_ne (SmoothMetrics.tangentNorm_nonneg g p w)
      (Ne.symm (fun hz => hw0 ((SmoothMetrics.tangentNorm_eq_zero_iff g p w).mp hz)))
    let v : UnitDirection g p := ⟨t⁻¹ • w, by
      rw [SmoothMetrics.tangentNorm_smul, abs_inv, abs_of_pos ht, inv_mul_cancel₀ ht.ne']⟩
    have hv : t • v.val = w := by
      change t • (t⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have htime := (Geo0701.C0210Fixed.minimizing_interval S g hn' hc C hC F hF p v).2.2.2.1 t
    have hm := htime.mpr ⟨ht.le, (ENNReal.ofReal_le_ofReal hw.le).trans (hcut v)⟩
    simpa only [hv] using hm.2
  refine ⟨hrad, ?_⟩
  intro E _hE
  obtain ⟨E₀, c, _, hnormal⟩ := (hpointwise S g hn' hc C hC F hF p r hr).mpr hcut
  obtain ⟨d, hd, _⟩ := change_normal_coordinates hnormal E
  refine ⟨d, hd, ?_⟩
  obtain ⟨_, _, _, _, htarget, hinverse⟩ := hd
  ext q
  constructor
  · intro hq
    have hq' : tangentNorm g p (E.symm (d q).val) < r := by
      have h := d.map_source hq
      rwa [htarget] at h
    have heq := (hinverse (d q) hq').2.trans (d.left_inv hq)
    change lengthDistance g p q < r
    rw [← heq, hrad _ hq']
    exact hq'
  · intro hq
    obtain ⟨w, hw⟩ := Geo0701.C0301.minimizingInitialVectorExists g C hC hc F hF p q
    let x : ModelSpace n .euclidean := ⟨E w, mem_univ _⟩
    have hx : tangentNorm g p (E.symm x.val) < r := by
      change lengthDistance g p q < r at hq
      simpa only [x, LinearEquiv.symm_apply_apply, hw.2] using hq
    have hxt : x ∈ d.target := by rw [htarget]; exact hx
    have heq := hw.1.symm.trans (by
      simpa only [x, LinearEquiv.symm_apply_apply] using (hinverse x hx).2)
    exact heq ▸ d.map_target hxt

theorem le_cut_time_of_regular_conditional :
    Specs.Geo0701.RegularPolarChart.leCutTimeOfRegular.{u} := by
  intro n M _ _ S g hn hc C hC F hF p r hr hinj hregular v
  by_contra! hcut
  have hn' : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  have hfin : cutTime g F p v ≠ ⊤ := ne_of_lt (hcut.trans_le le_top)
  let t := (cutTime g F p v).toReal
  have hinterval := (Geo0701.C0210Fixed.minimizing_interval S g hn' hc C hC F hF p v).2.2.2.2.1 hfin
  have ht : 0 < t := hinterval.2.1
  have htr : t < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp (by
    simpa only [t, ENNReal.ofReal_toReal hfin] using hcut)
  have hw : t • v.val ∈ fiberBall g p r := by
    change tangentNorm g p (t • v.val) < r
    rw [SmoothMetrics.tangentNorm_smul, abs_of_pos ht, v.property, mul_one]
    exact htr
  obtain ⟨R, hR, _⟩ := CurvatureAlgebra.tensor_exists_unique C
  rcases (Geo0701.C0210Fixed.finite_cut S g hn' hc C hC R hR F hF p v hfin).2 with
    ⟨htdom, hconj⟩ | ⟨z, hzne, hz⟩
  · exact ((ExponentialJacobi.conjugacy_singularity S g C hC R hR F hF
      p v.val t ht htdom).mp hconj) (hregular _ hw)
  · have hz' : z ∈ fiberBall g p r := by
      change tangentNorm g p z < r
      rw [hz.2, hinterval.2.2]
      exact htr
    exact hzne (hinj hz' hw hz.1)

end Geo0701.RegularPolarChart

universe v8_closure_292ae3655b85f549_u0
theorem _root_.«Geo0701».«RegularPolarChart».«le_cut_time_of_regular» : _root_.«Specs».«Geo0701».«RegularPolarChart».«leCutTimeOfRegular».{v8_closure_292ae3655b85f549_u0} :=
  @_root_.«Geo0701».«RegularPolarChart».«le_cut_time_of_regular_conditional».{v8_closure_292ae3655b85f549_u0}
theorem _root_.«Geo0701».«RegularPolarChart».«normal_chart_of_le_cut_time» : _root_.«Specs».«Geo0701».«RegularPolarChart».«normalChartOfLeCutTime».{v8_closure_292ae3655b85f549_u0} :=
  @_root_.«Geo0701».«RegularPolarChart».«normal_chart_of_le_cut_time_conditional».{v8_closure_292ae3655b85f549_u0} (@_root_.«Geo0701».«PointwiseInjectivity».«diffeo_ball_iff_le_cut_time».{v8_closure_292ae3655b85f549_u0})
