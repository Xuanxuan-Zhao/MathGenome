import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.RayRigidity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Geo0702.Causal.RayRigidity

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData
  P202.ExponentialData P202.ExponentialJacobiData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
  Specs.Geo0702.Causal.RayRigidity Specs.Geo0702.Causal.LipschitzCalculus
open Set Filter MeasureTheory
open scoped Topology

open private integral_congr_Ioo from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules
open private lipschitz_comp_of_chart_extensions from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LipschitzCalculus
open private log_chart_derivative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PseudoGauss
open private energy_derivative segment_in_interval from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {C : Connection (tangentBundle S)}
  {F : CurveFamily (Phase S)} {U : Set M}
  (N : ConvexNormalNeighborhood C F U) (p : U)

private theorem log_comp_ac {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : LocallyLipschitzInChartsOn S c (Icc a b))
    (hm : MapsTo c (Icc a b) U) (G : Euclidean n → E)
    (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 G (selectedCoordinates S p (N.log p (c t)))) :
    AbsolutelyContinuousOnInterval (fun t => G (selectedCoordinates S p (N.log p (c t)))) a b := by
  obtain ⟨K, hK⟩ := lipschitz_comp_of_chart_extensions
    (f := fun q => G (selectedCoordinates S p (N.log p q))) hc (by
      intro t ht e he hpe
      obtain ⟨W, hW, htW, L, hL, heq⟩ := (N.fiberSmooth p p.property).2.2.1
        e he (c t) ⟨hm ht, hpe⟩
      have hval : L (e (c t)).val = selectedCoordinates S p (N.log p (c t)) :=
        heq.self_of_nhds
      refine ⟨G ∘ L, ?_, ?_⟩
      · have hG' : ContDiffAt ℝ 1 G (L (e (c t)).val) := by
          rw [hval]
          exact hG t ht
        exact hG'.comp _ ((hL.contDiffAt (hW.mem_nhds htW)).of_le (by simp))
      · filter_upwards [heq] with q hq
        exact congrArg G hq)
  rw [← uIcc_of_le hab] at hK
  exact hK.absolutelyContinuousOnInterval

private theorem linear_log_ac {c : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : LocallyLipschitzInChartsOn S c (Icc a b)) (hm : MapsTo c (Icc a b) U)
    (L : TangentSpace S p.val →ₗ[ℝ] ℝ) :
    AbsolutelyContinuousOnInterval (fun t => L (N.log p (c t))) a b := by
  let K := selectedCoordinates S p
  let LL : Euclidean n →L[ℝ] ℝ := (L.comp K.symm.toLinearMap).toContinuousLinearMap
  have hac := log_comp_ac N p hab hc hm LL (fun _ _ => LL.contDiff.contDiffAt)
  apply hac.congr
  intro t _
  change L (K.symm (K (N.log p (c t)))) = L (N.log p (c t))
  rw [LinearEquiv.symm_apply_apply]

private theorem proportional_log_derivative {c : ℝ → M} {t k : ℝ} (ht : c t ∈ U)
    (hv : HasVelocityAt S c t (velocity S c t))
    (hk : velocity S c t = k • N.radialVector p ⟨c t, ht⟩) :
    HasDerivAt (fun s => selectedCoordinates S p (N.log p (c s)))
      (k • selectedCoordinates S p (N.log p (c t))) t := by
  let q : U := ⟨c t, ht⟩
  obtain ⟨d, hd, hq⟩ := S.smoothStructure.property.1.1 (c t)
  let D := (tangentStructure S).fiberCoordinates.equiv d hd q hq
  let K := selectedCoordinates S p
  obtain ⟨L, hL, hInv⟩ := log_chart_derivative N p q d hd hq
  let e := (N.segment p p.property q q.property).2.1
  let A := (castTangent S e).toLinearMap.comp (fiberDifferential S F p (N.log p q))
  let B := D.toLinearMap.comp (A.comp K.symm.toLinearMap)
  have hB (x : Euclidean n) : B (L x) = x := by
    change D (A (K.symm (L x))) = x
    rw [show A (K.symm (L x)) = D.symm x from hInv x, D.apply_symm_apply]
  -- The log differential is a right inverse in coordinates of equal finite dimension.
  have hBi : Function.Injective B := LinearMap.injective_iff_surjective.mpr
    (fun x => ⟨L x, hB x⟩)
  have hscalar : L (D (velocity S c t)) = k • K (N.log p q) := by
    apply hBi
    rw [hB, map_smul]
    change D (velocity S c t) = k • D (A (K.symm (K (N.log p q))))
    rw [LinearEquiv.symm_apply_apply, ← map_smul]
    exact congrArg D hk
  have hcoord := P202.Geometry.PiecewiseCurves.hasVelocityAt_coordinates hv d hd hq
  have hchain := hL.comp_hasDerivAt t hcoord
  have hrep : (fun s => K (N.log p (d.symm ⟨(d (c s)).val, mem_univ _⟩))) =ᶠ[𝓝 t]
        (fun s => K (N.log p (c s))) := by
    filter_upwards [hv.1.eventually_mem (d.open_source.mem_nhds hq)] with s hs
    rw [show (⟨(d (c s)).val, mem_univ _⟩ : ModelSpace n .euclidean) = d (c s)
      from Subtype.ext rfl, d.left_inv hs]
  change HasDerivAt _ (L (D (velocity S c t))) t at hchain
  rw [hscalar] at hchain
  exact hchain.congr_of_eventuallyEq hrep.symm

private theorem centered_log_zero : N.log p p = 0 := by
  obtain ⟨d, hd, hp⟩ := S.smoothStructure.property.1.1 p.val
  exact (PseudoGauss.log_differential_at_center N p d hd hp).1

private theorem log_zero_iff {q : M} (hq : q ∈ U) : N.log p q = 0 ↔ q = p.val := by
  constructor
  · intro hz
    have h := (N.segment p p.property q hq).2.1
    change fiberExponential F p (N.log p q) = q at h
    rw [hz, (P202.Geometry.ExponentialNormalCoordinates.zero_section_at
      C F N.maximalFamily p).2] at h
    exact h.symm
  · rintro rfl
    exact centered_log_zero N p

private theorem ac_monotone {f : ℝ → ℝ} {l r : ℝ} (hlr : l ≤ r)
    (hf : AbsolutelyContinuousOnInterval f l r)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo l r), 0 ≤ deriv f t) :
    MonotoneOn f (Icc l r) := by
  intro x hx y hy hxy
  have hsub : AbsolutelyContinuousOnInterval f x y := hf.mono (by
    simpa only [uIcc_of_le hlr, uIcc_of_le hxy] using Icc_subset_Icc hx.1 hy.2)
  have hd' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hx.1 hy.2) le_rfl) hd
  apply sub_nonneg.mp
  rw [← hsub.integral_deriv_eq_sub, intervalIntegral.integral_of_le hxy,
    ← restrict_Ioo_eq_restrict_Ioc]
  exact integral_nonneg_of_ae hd'

private theorem positive_covector (o : TimeOrientation g) (x : M) :
    ∃ A : TangentSpace S x →ₗ[ℝ] ℝ, ∀ z ∈ o.closedFuture x, z ≠ 0 → 0 < A z := by
  obtain ⟨e, _, _, _, hcone, _⟩ := ConeAlgebra.adaptedCoordinates o x
  refine ⟨(LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp e.toLinearMap, ?_⟩
  intro z hz hnz
  change 0 < (e z).1
  have hle := (hcone z).mp hz
  by_contra! hneg
  have htime : (e z).1 = 0 := le_antisymm hneg ((norm_nonneg _).trans hle)
  have hnorm : ‖(e z).2‖ = 0 := le_antisymm (hle.trans hneg) (norm_nonneg _)
  have he : e z = 0 := Prod.ext htime (norm_eq_zero.mp hnorm)
  exact hnz (e.injective (he.trans e.map_zero.symm))

theorem ray_rigidity : RayRigidityType.{u} := by
  intro n M inst S g C F U N o hC c a b l r hc hm hal hlr hrb hn hpar
  let p : U := ⟨c a, hm (left_mem_Icc.mpr hc.1)⟩
  let K := selectedCoordinates S p
  let w : ℝ → Euclidean n := fun t => K (N.log p (c t))
  have hc' := causal_restrict hc hal hlr hrb
  have hsub := Icc_subset_Icc hal hrb
  have hm' := hm.mono_left hsub
  have hclosed := (LocalReach.causal_comparison N o hC c a b hc hm).1
  obtain ⟨B, hB⟩ := positive_covector o p
  have hr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  have hBr := hB _ (hclosed r (hsub hr)) (hn r hr)
  refine ⟨⟨(B (N.log p (c r)))⁻¹ • B, inv_mul_cancel₀ hBr.ne'⟩, ?_⟩
  intro L hL
  let A : Euclidean n →L[ℝ] ℝ := (B.comp K.symm.toLinearMap).toContinuousLinearMap
  let α : ℝ → ℝ := fun t => A (w t)
  have hpos (t : ℝ) (ht : t ∈ Icc l r) : 0 < α t := by
    change 0 < B (K.symm (K (N.log p (c t))))
    rw [LinearEquiv.symm_apply_apply]
    exact hB _ (hclosed t (hsub ht)) (hn t ht)
  have hder : ∀ᵐ t ∂volume.restrict (Ioo l r),
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt w (k • w t) t := by
    filter_upwards [hc'.2.2, hpar, ae_restrict_mem measurableSet_Ioo] with t hv hk ht
    obtain ⟨_, _, k, hk, he⟩ := hk
    exact ⟨k, hk, proportional_log_derivative N p (hm' (Ioo_subset_Icc_self ht)) hv.1 he⟩
  have hα : AbsolutelyContinuousOnInterval α l r :=
    log_comp_ac N p hlr hc'.2.1 hm' A (fun _ _ => A.contDiff.contDiffAt)
  have hmono : MonotoneOn α (Icc l r) := by
    apply ac_monotone hlr hα
    filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    obtain ⟨k, hk, hw⟩ := ht
    have hd := A.hasFDerivAt.comp_hasDerivAt t hw
    change HasDerivAt α (A (k • w t)) t at hd
    rw [hd.deriv, map_smul, smul_eq_mul]
    exact mul_nonneg hk (hpos _ (Ioo_subset_Icc_self ht')).le
  -- The positive cone covector gives a smooth normalization on the nonzero arc.
  let direction : ℝ → Euclidean n := fun t => (α t)⁻¹ • w t
  have hdac : AbsolutelyContinuousOnInterval direction l r :=
    log_comp_ac N p hlr hc'.2.1 hm' (fun x => (A x)⁻¹ • x) (by
      intro t ht
      exact (A.contDiff.contDiffAt.inv (hpos t ht).ne').smul contDiffAt_id)
  have hd0 : ∀ᵐ t ∂volume.restrict (Ioo l r), HasDerivAt direction 0 t := by
    filter_upwards [hder, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    obtain ⟨k, _, hw⟩ := ht
    have hd := A.hasFDerivAt.comp_hasDerivAt t hw
    change HasDerivAt α (A (k • w t)) t at hd
    rw [map_smul, smul_eq_mul] at hd
    have hne := (hpos t (Ioo_subset_Icc_self ht')).ne'
    have hdd := (hd.inv hne).smul hw
    convert hdd using 1
    rw [smul_smul, ← add_smul]
    change 0 = ((α t)⁻¹ * k + -(k * α t) / α t ^ 2) • w t
    have he : (α t)⁻¹ * k + -(k * α t) / α t ^ 2 = 0 := by field_simp; ring
    rw [he, zero_smul]
  have hd0' : ∀ᵐ t, t ∈ uIcc l r → HasDerivAt direction 0 t := by
    rw [uIcc_of_le hlr]
    apply (ae_restrict_iff' measurableSet_Icc).mp
    rwa [← restrict_Ioo_eq_restrict_Icc]
  obtain ⟨z, hz⟩ := hdac.const_of_ae_hasDerivAt_zero hd0'
  rw [uIcc_of_le hlr] at hz
  have hray (t : ℝ) (ht : t ∈ Icc l r) :
      N.log p (c t) = (α t / α r) • N.log p (c r) := by
    apply K.injective
    rw [map_smul]
    change w t = (α t / α r) • w r
    have he : direction t = direction r := (hz t ht).trans (hz r hr).symm
    change (α t)⁻¹ • w t = (α r)⁻¹ • w r at he
    calc
      w t = α t • ((α t)⁻¹ • w t) := by
        rw [smul_smul, mul_inv_cancel₀ (hpos t ht).ne', one_smul]
      _ = (α t / α r) • w r := by rw [he, smul_smul, div_eq_mul_inv]
  have hρ (t : ℝ) (ht : t ∈ Icc l r) : L (N.log p (c t)) = α t / α r := by
    rw [hray t ht, map_smul, hL, smul_eq_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · exact linear_log_ac N p hlr hc'.2.1 hm' L
  · intro x hx y hy hxy
    change L (N.log p (c x)) ≤ L (N.log p (c y))
    rw [hρ x hx, hρ y hy]
    exact div_le_div_of_nonneg_right (hmono hx hy hxy) (hpos r hr).le
  · intro t ht
    change 0 < L (N.log p (c t)) ∧ N.log p (c t) = L (N.log p (c t)) • N.log p (c r)
    rw [hρ t ht]
    exact ⟨div_pos (hpos t ht) (hpos r hr), hray t ht⟩

theorem no_return : NoReturnType.{u} := by
  intro n M inst S g o h U hchart c a b hc hm hend
  obtain ⟨e, he, hU, _, i, B, hB, hcone⟩ := hchart
  have hm' : MapsTo c (Icc a b) e.source := fun _ hx => hU (hm hx)
  obtain ⟨_, hi, hint⟩ := chart_calculus hc.1 hc.2.1 e he hm'
  let L : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let f := fun s => L (chartVelocity e he c s)
  have hfi : IntervalIntegrable f volume a b :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  have hbound : ∀ᵐ s ∂volume.restrict (Ioo a b), B * speed h c s ≤ f s := by
    filter_upwards [hc.2.2, ae_restrict_mem measurableSet_Ioo] with s hs hsi
    have hpt := hm' (Ioo_subset_Icc_self hsi)
    change B * speed h c s ≤ chartVelocity e he c s i
    rw [Specs.Geo0702.Causal.LipschitzCalculus.chartVelocity, dite_eq_left hpt]
    exact hcone _ hpt _ hs.2
  have hnn : ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ f s := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hbound] with s hs
    exact (mul_nonneg hB.le (P202.Geometry.SmoothMetrics.tangentNorm_nonneg h _ _)).trans hs
  have hz : (∫ s in a..b, f s) = 0 := by
    change (∫ s in a..b, L (chartVelocity e he c s)) = 0
    rw [L.intervalIntegral_comp_comm hi, hint, hend, sub_self, map_zero]
  have hzero := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hc.1 hnn hfi).mp hz
  rw [← restrict_Ioo_eq_restrict_Ioc] at hzero
  have hcv : chartVelocity e he c =ᵐ[volume.restrict (Ioo a b)] 0 := by
    filter_upwards [hzero, hbound, ae_restrict_mem measurableSet_Ioo] with s hz hb hs
    change f s = 0 at hz
    rw [hz] at hb
    have hh : speed h c s = 0 := (nonpos_of_mul_nonpos_right hb hB).antisymm
      (P202.Geometry.SmoothMetrics.tangentNorm_nonneg h _ _)
    have hv := (P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff h _ _).mp hh
    simp [Specs.Geo0702.Causal.LipschitzCalculus.chartVelocity, hm' (Ioo_subset_Icc_self hs), hv]
  intro t ht
  have hct := causal_restrict hc le_rfl ht.1 ht.2
  have hmt := hm'.mono_left (Icc_subset_Icc le_rfl ht.2)
  have hEt := (chart_calculus ht.1 hct.2.1 e he hmt).2.2
  have hcv' := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl ht.2) le_rfl) hcv
  have hI := integral_congr_Ioo ht.1 hcv'
  change (∫ s in a..t, chartVelocity e he c s) = (∫ _ in a..t, (0 : Euclidean n)) at hI
  rw [hEt, intervalIntegral.integral_zero] at hI
  exact e.toPartialEquiv.injOn (hm' ht) (hm' (left_mem_Icc.mpr hc.1))
    (Subtype.ext (sub_eq_zero.mp hI))

private theorem radial_ne_zero (q : U) (hv : N.log p q ≠ 0) :
    N.radialVector p q ≠ 0 := by
  intro hz
  let v := N.log p q
  let z : Phase S := ⟨p.val, v⟩
  let e := (N.segment p p.property q q.property).2.1
  have ht := N.timeOne p p.property q q.property
  have hf := N.maximalFamily z
  change castTangent S e (fiberDifferential S F p v v) = 0 at hz
  rw [PseudoGauss.terminal_velocity C F N.maximalFamily p v ht] at hz
  have hz' := (castTangent S e).injective (hz.trans (map_zero (castTangent S e)).symm)
  have heq := AffineGeodesics.zero_velocity C (F.interval z) (F.curve z) hf.2.2.1
    1 ht hz' hf.1
  rw [hf.2.1] at heq
  have hpq : p.val = q.val := (congrArg Sigma.fst heq).trans e
  exact hv ((log_zero_iff N p q.property).mpr hpq.symm)

theorem null_prefix : NullPrefixType.{u} := by
  intro n M inst S g C F U N o hC h hchart c a b t hc hm ht henergy
  let p : U := ⟨c a, hm (left_mem_Icc.mpr hc.1)⟩
  let q : U := ⟨c t, hm ht⟩
  let v := N.log p q
  let w := N.log p ∘ c
  have hct := causal_restrict hc le_rfl ht.1 ht.2
  have hmt := hm.mono_left (Icc_subset_Icc le_rfl ht.2)
  have hcomp := LocalReach.causal_comparison N o hC c a t hct hmt
  have hzero : ∀ s ∈ Icc a t, N.logEnergy g.toPseudoMetric p (c s) = 0 := by
    intro s hs
    exact (LocalReach.energy_monotonicity N o hC c a b hc hm).2.2
      s ⟨hs.1, hs.2.trans ht.2⟩ t ht hs.2 henergy
  have hlength := hcomp.2
  rw [henergy, neg_zero, Real.sqrt_zero] at hlength
  refine ⟨hlength.antisymm (intervalIntegral.integral_nonneg ht.1
    (fun s _ => Real.sqrt_nonneg _)), ?_⟩
  by_cases hq : c t = c a
  · exact Or.inl (no_return o h hchart hct hmt hq)
  have hv : v ≠ 0 := fun hz => hq ((log_zero_iff N p q.property).mp hz)
  obtain ⟨A, hpos⟩ := positive_covector o p
  have hvc := hcomp.1 t (right_mem_Icc.mpr ht.1)
  have hAv := hpos v hvc hv
  let L : TangentSpace S (c a) →ₗ[ℝ] ℝ := (A v)⁻¹ • A
  have hL : L v = 1 := inv_mul_cancel₀ hAv.ne'
  let ρ := L ∘ w
  have hac : AbsolutelyContinuousOnInterval ρ a t :=
    linear_log_ac N p ht.1 hct.2.1 hmt L
  have hρa : ρ a = 0 := by
    change L (N.log p p) = 0
    rw [centered_log_zero N p, map_zero]
  have hray (s : ℝ) (hs : s ∈ Icc a t) (hws : w s ≠ 0) :
      MonotoneOn ρ (Icc s t) ∧ ∀ x ∈ Icc s t, 0 < ρ x ∧ w x = ρ x • v := by
    -- A later return would make the entire subarc from the center constant.
    have hns (x : ℝ) (hx : x ∈ Icc s t) : w x ≠ 0 := by
      intro hz
      have hx' : x ∈ Icc a t := ⟨hs.1.trans hx.1, hx.2⟩
      have hcx := causal_restrict hct le_rfl hx'.1 hx'.2
      have hmx := hmt.mono_left (Icc_subset_Icc le_rfl hx'.2)
      have hret := no_return o h hchart hcx hmx ((log_zero_iff N p (hmx ⟨hx'.1, le_rfl⟩)).mp hz)
      exact hws ((log_zero_iff N p (hmt hs)).mpr (hret s ⟨hs.1, hx.1⟩))
    have hcs := causal_restrict hct hs.1 hs.2 le_rfl
    have hpar : ∀ᵐ x ∂volume.restrict (Ioo s t),
        ∃ (hp : c a ∈ U) (hx : c x ∈ U) (k : ℝ), 0 ≤ k ∧
          velocity S c x = k • N.radialVector ⟨c a, hp⟩ ⟨c x, hx⟩ := by
      filter_upwards [hcs.2.2, ae_restrict_mem measurableSet_Ioo] with x hd hx
      have hx' : x ∈ Icc a t := ⟨hs.1.trans hx.1.le, hx.2.le⟩
      let y : U := ⟨c x, hmt hx'⟩
      let P := N.radialVector p y
      have hE : N.logEnergy g.toPseudoMetric p ∘ c =ᶠ[𝓝 x] (fun _ => 0) :=
        Filter.eventually_of_mem (Icc_mem_nhds (hs.1.trans_lt hx.1) hx.2) hzero
      have hdr := energy_derivative N hC p y.property hd.1
      have hd0 := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hE
      have hcross : g.toPseudoMetric.form (c x) P (velocity S c x) = 0 := by
        linarith [hdr.unique hd0]
      have hnull : g.toPseudoMetric.form (c x) P P = 0 :=
        (PseudoGauss.energy g.toPseudoMetric hC N p y).1.trans (hzero x hx')
      by_cases hvel : velocity S c x = 0
      · exact ⟨p.property, y.property, 0, le_rfl, by rw [hvel, zero_smul]⟩
      have hP := LocalReach.radial_vector_closed N o hC p y (hcomp.1 x hx')
      have hPn := radial_ne_zero N p y (hns x (Ioo_subset_Icc_self hx))
      have heq : -g.toPseudoMetric.form (c x) P (velocity S c x) =
          Real.sqrt (-g.toPseudoMetric.form (c x) P P) *
            Real.sqrt (-g.toPseudoMetric.form (c x) (velocity S c x) (velocity S c x)) := by
        rw [hnull, hcross, neg_zero, Real.sqrt_zero, zero_mul]
      obtain ⟨k, hk, hk'⟩ :=
        (ConeAlgebra.reverseCauchySchwarzEquality o (c x) P (velocity S c x)
          hP hd.2 hPn hvel).mp heq
      exact ⟨p.property, y.property, k, hk.le, hk'⟩
    have hrigid := (ray_rigidity N o hC c a t s t hct hmt hs.1 hs.2 le_rfl hns hpar).2 L hL
    exact hrigid.2
  have hrad (s : ℝ) (hs : s ∈ Icc a t) : w s = ρ s • v ∧ 0 ≤ ρ s := by
    by_cases hws : w s = 0
    · have hz : ρ s = 0 := by
        change L (w s) = 0
        rw [hws, map_zero]
      simp [hws, hz]
    obtain ⟨hpos, heq⟩ := (hray s hs hws).2 s ⟨le_rfl, hs.2⟩
    exact ⟨heq, hpos.le⟩
  have hmon : MonotoneOn ρ (Icc a t) := by
    intro x hx y hy hxy
    by_cases hwx : w x = 0
    · have hz : ρ x = 0 := by
        change L (w x) = 0
        rw [hwx, map_zero]
      exact hz ▸ (hrad y hy).2
    exact (hray x hx hwx).1 ⟨le_rfl, hx.2⟩ ⟨hxy, hy.2⟩ hxy
  have hmap : MapsTo ρ (Icc a t) (Icc 0 1) := fun s hs =>
    ⟨(hrad s hs).2, (hmon hs (right_mem_Icc.mpr ht.1) hs.2).trans_eq hL⟩
  have hsurj : SurjOn ρ (Icc a t) (Icc 0 1) := by
    have hcont : ContinuousOn ρ (Icc a t) := by
      simpa only [uIcc_of_le ht.1] using hac.continuousOn
    change Icc (0 : ℝ) 1 ⊆ ρ '' Icc a t
    have h := intermediate_value_Icc ht.1 hcont
    simpa only [hρa, show ρ t = 1 from hL] using h
  refine Or.inr ⟨⟨hv, henergy⟩, hvc, ρ, hac, hmon, hmap, hsurj, hρa, hL, ?_, ?_⟩
  · intro s hs
    refine ⟨(hrad s hs).1, ?_⟩
    have hexp := (N.segment p p.property (c s) (hmt hs)).2.1
    change fiberExponential F p (w s) = c s at hexp
    rw [(hrad s hs).1] at hexp
    exact hexp.symm.trans (P202.Geometry.ExponentialNormalCoordinates.radial_identity_at
      C F N.maximalFamily p v (ρ s) (segment_in_interval N p q (hmap hs))).2
  · intro J hJ s hs
    change ρ s = J (w s)
    rw [(hrad s hs).1, map_smul, hJ, smul_eq_mul, mul_one]

end Geo0702.Causal.RayRigidity
