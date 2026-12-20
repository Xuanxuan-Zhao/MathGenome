import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ArcRules
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LipschitzCalculus
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PathIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open SmoothManifolds.TangentBundleData SmoothManifolds.MapData
open P202.CurveData P202.MetricData
open P202.Geometry.PiecewiseCurves (velocity_eq HasVelocityAt.congr HasVelocityAt.reparam speed_congr_of_eventuallyEq)
open P202.Geometry.SmoothMetrics (tangentNorm_nonneg tangentNorm_eq_zero_iff tangentNorm_smul)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.LipschitzCalculus
open Specs.Geo0702.Causal.ArcRules
open Set Filter MeasureTheory
open scoped Topology BigOperators

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {o : TimeOrientation g} {c d : ℝ → M} {a b l r : ℝ}

private theorem locallyLipschitz_mono {J K : Set ℝ}
    (hc : LocallyLipschitzInChartsOn S c J) (h : K ⊆ J) :
    LocallyLipschitzInChartsOn S c K := by
  refine ⟨hc.1.mono h, fun t ht => ?_⟩
  obtain ⟨e, he, hp, U, hU, hm, L, hL⟩ := hc.2 t (h ht)
  exact ⟨e, he, hp, U, nhdsWithin_mono t h hU, hm, L, hL⟩

theorem causal_restrict : CausalRestrict.{u} := by
  intro n M _ S g o c a b l r hc hl hlr hr
  exact ⟨hlr, locallyLipschitz_mono hc.2.1 (Icc_subset_Icc hl hr),
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hl hr) le_rfl) hc.2.2⟩

private theorem integral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f j : ℝ → E} (hab : a ≤ b) (heq : f =ᵐ[volume.restrict (Ioo a b)] j) :
    (∫ t in a..b, f t) = ∫ t in a..b, j t := by
  apply intervalIntegral.integral_congr_ae_restrict
  rwa [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]

private theorem lorentzianSpeed_congr {t : ℝ}
    (hc : HasVelocityAt S c t (velocity S c t)) (heq : c =ᶠ[𝓝 t] d) :
    lorentzianSpeed g.toPseudoMetric c t = lorentzianSpeed g.toPseudoMetric d t := by
  unfold lorentzianSpeed
  rw [velocity_eq (HasVelocityAt.congr hc heq)]
  have transport (p q : M) (e : p = q) (v : TangentSpace S p) :
      g.toPseudoMetric.form p v v =
        g.toPseudoMetric.form q (cast (congrArg (TangentSpace S) e) v)
          (cast (congrArg (TangentSpace S) e) v) := by subst q; rfl
  rw [← transport _ _ heq.eq_of_nhds]

private theorem subdivision_integral {k : ℕ} (node : Fin (k + 1) → ℝ)
    (hn : Monotone node) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (node 0) (node (Fin.last k))) :
    (∫ t in (node 0)..(node (Fin.last k)), f t) =
      ∑ i : Fin k, ∫ t in (node i.castSucc)..(node i.succ), f t := by
  let s (j : ℕ) := node ⟨min j k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hs (j : ℕ) (hj : j ≤ k) : s j = node ⟨j, Nat.lt_succ_of_le hj⟩ :=
    congrArg node (Fin.ext (min_eq_left hj))
  have hh : ∀ j < k, IntervalIntegrable f volume (s j) (s (j + 1)) := by
    intro j hj
    rw [hs j hj.le, hs (j + 1) hj]
    apply hf.mono_set
    rw [uIcc_of_le (hn (by exact Nat.le_succ j)), uIcc_of_le (hn (Fin.zero_le _))]
    exact Icc_subset_Icc (hn (Fin.zero_le _)) (hn (Fin.le_last _))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [hs 0 (Nat.zero_le _), hs k le_rfl, ← Fin.sum_univ_eq_sum_range] at hsum
  refine hsum.symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i i.isLt.le, hs (i + 1) i.isLt]
  rfl

theorem causal_subdivision_lengths : CausalSubdivisionLengths.{u} := by
  intro n M _ S g o k node c piece hn hc hp
  obtain ⟨hh, hg⟩ := speeds_intervalIntegrable hc.1 hc.2.1
  have hpiece (i : Fin k) := causal_restrict hc (hn (Fin.zero_le _))
    (hn (Fin.castSucc_le_succ i)) (hn (Fin.le_last _))
  have hevent (i : Fin k) : ∀ᵐ t ∂volume.restrict (Ioo (node i.castSucc) (node i.succ)),
      HasVelocityAt S c t (velocity S c t) ∧ c =ᶠ[𝓝 t] piece i := by
    filter_upwards [(hpiece i).2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
    exact ⟨hv.1, mem_of_superset (Icc_mem_nhds ht.1 ht.2) (fun _ hs => hp i hs)⟩
  constructor
  · unfold lorentzianLength
    rw [subdivision_integral node hn (hg g)]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_Ioo (hpiece i).1
    filter_upwards [hevent i] with t ht using lorentzianSpeed_congr ht.1 ht.2
  · intro h
    rw [subdivision_integral node hn (hh h)]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_Ioo (hpiece i).1
    filter_upwards [hevent i] with t ht using speed_congr_of_eventuallyEq h ht.1 ht.2

theorem time_chart_increase : TimeChartIncrease.{u} := by
  intro n M _ S g o h e he B hB i hcone c a b hc hmap l r hal hlr hrb
  have hh := causal_restrict hc hal hlr hrb
  have hm := hmap.mono_left (Icc_subset_Icc hal hrb)
  obtain ⟨_, hi, hint⟩ := chart_calculus hh.1 hh.2.1 e he hm
  have hs := (speeds_intervalIntegrable hh.1 hh.2.1).1 h
  let L : Euclidean n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hLi : IntervalIntegrable (fun t => L (chartVelocity e he c t)) volume l r :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  have hle : (fun t => B * speed h c t) ≤ᵐ[volume.restrict (Icc l r)]
      (fun t => L (chartVelocity e he c t)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hh.2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
    have hpt := hm (Ioo_subset_Icc_self ht)
    change B * speed h c t ≤ chartVelocity e he c t i
    rw [chartVelocity, dite_eq_left hpt]
    exact hcone _ hpt _ hv.2
  have hestimate := intervalIntegral.integral_mono_ae_restrict hlr (hs.const_mul B) hLi hle
  rw [intervalIntegral.integral_const_mul, L.intervalIntegral_comp_comm hi, hint, L.map_sub]
    at hestimate
  have hnn (t : ℝ) : 0 ≤ speed h c t := tangentNorm_nonneg h _ _
  have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hlr (fun t _ => hnn t)
  change B * (∫ t in l..r, speed h c t) ≤ (e (c r)).val i - (e (c l)).val i at hestimate
  have hconst (heq : (e (c l)).val i = (e (c r)).val i) :
      ∀ t ∈ Icc l r, c t = c l := by
    have hz : (∫ t in l..r, speed h c t) = 0 := by
      rw [heq, sub_self] at hestimate
      exact (nonpos_of_mul_nonpos_right hestimate hB).antisymm hnonneg
    have hzero := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hlr
      (Eventually.of_forall hnn) hs).mp hz
    intro t ht
    have hlt := causal_restrict hh le_rfl ht.1 ht.2
    have hmap' := hm.mono_left (Icc_subset_Icc le_rfl ht.2)
    obtain ⟨_, _, hint'⟩ := chart_calculus hlt.1 hlt.2.1 e he hmap'
    have hz' : chartVelocity e he c =ᵐ[volume.restrict (Ioo l t)] 0 := by
      have hzero' := ae_mono
        (Measure.restrict_mono (show Ioo l t ⊆ Ioc l r from
          (Ioo_subset_Ioo le_rfl ht.2).trans Ioo_subset_Ioc_self) le_rfl) hzero
      filter_upwards [hzero', ae_restrict_mem measurableSet_Ioo] with s hzs hs'
      have hp := hmap' (Ioo_subset_Icc_self hs')
      change speed h c s = 0 at hzs
      have hv := (tangentNorm_eq_zero_iff h _ _).mp hzs
      simp [chartVelocity, hp, hv]
    have hint0 := integral_congr_Ioo ht.1 hz'
    change (∫ s in l..t, chartVelocity e he c s) = (∫ _ in l..t, (0 : Euclidean n)) at hint0
    rw [intervalIntegral.integral_zero, hint'] at hint0
    exact e.toPartialEquiv.injOn (hmap' ⟨ht.1, le_rfl⟩) (hmap' ⟨le_rfl, ht.1⟩)
      (Subtype.ext (sub_eq_zero.mp hint0))
  refine ⟨hestimate, hconst, ?_⟩
  rintro ⟨t, ht, hne⟩
  exact lt_of_le_of_ne (by nlinarith [mul_nonneg hB.le hnonneg])
    (fun heq => hne (hconst heq t ht))

private theorem locallyLipschitz_reparam {J K : Set ℝ} {φ : ℝ → ℝ} {L : NNReal}
    (hc : LocallyLipschitzInChartsOn S c J) (hφ : LipschitzWith L φ)
    (hm : MapsTo φ K J) : LocallyLipschitzInChartsOn S (c ∘ φ) K := by
  refine ⟨hc.1.comp hφ.continuous.continuousOn hm, fun t ht => ?_⟩
  obtain ⟨e, he, hp, U, hU, hmap, D, hD⟩ := hc.2 (φ t) (hm ht)
  exact ⟨e, he, hp, φ ⁻¹' U, (hφ.continuous.continuousWithinAt.tendsto_nhdsWithin hm) hU,
    hmap.comp (mapsTo_preimage _ _), D * L,
    hD.comp hφ.lipschitzOnWith (mapsTo_preimage _ _)⟩

private theorem affine_lipschitz (m k : ℝ) :
    LipschitzWith ⟨|m|, abs_nonneg m⟩ (fun t : ℝ => m * t + k) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  change |m * x + k - (m * y + k)| ≤ |m| * |x - y|
  rw [show m * x + k - (m * y + k) = m * (x - y) by ring, abs_mul]

private theorem affine_qmp {m : ℝ} (hm : m ≠ 0) (k : ℝ) :
    QuasiMeasurePreserving (fun t : ℝ => m * t + k) volume volume := by
  have hm' : QuasiMeasurePreserving (fun t : ℝ => m * t) volume volume :=
    ⟨(continuous_const.mul continuous_id).measurable, by
      rw [Real.map_volume_mul_left hm]
      exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  exact (quasiMeasurePreserving_add_right volume k).comp hm'

private theorem velocity_affine {m k t : ℝ}
    (hc : HasVelocityAt S c (m * t + k) (velocity S c (m * t + k))) :
    HasVelocityAt S (fun t => c (m * t + k)) t (m • velocity S c (m * t + k)) := by
  exact HasVelocityAt.reparam (φ := fun t => m * t + k) hc
    (by simpa using (((hasDerivAt_id t).const_mul m).add_const k))

private theorem lorentzianSpeed_reparam {φ : ℝ → ℝ} {m t : ℝ}
    (hc : HasVelocityAt S c (φ t) (velocity S c (φ t))) (hφ : HasDerivAt φ m t) :
    lorentzianSpeed g.toPseudoMetric (c ∘ φ) t =
      |m| * lorentzianSpeed g.toPseudoMetric c (φ t) := by
  unfold lorentzianSpeed
  rw [velocity_eq (HasVelocityAt.reparam hc hφ)]
  simp only [Function.comp_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show -(m * (m * g.toPseudoMetric.form (c (φ t))
      (velocity S c (φ t)) (velocity S c (φ t)))) =
      m ^ 2 * -(g.toPseudoMetric.form (c (φ t))
      (velocity S c (φ t)) (velocity S c (φ t))) by ring,
    Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq_eq_abs]

private theorem speed_reparam {φ : ℝ → ℝ} {m t : ℝ} (h : RiemannianMetric S)
    (hc : HasVelocityAt S c (φ t) (velocity S c (φ t))) (hφ : HasDerivAt φ m t) :
    speed h (c ∘ φ) t = |m| * speed h c (φ t) := by
  unfold speed
  rw [velocity_eq (HasVelocityAt.reparam hc hφ), tangentNorm_smul]
  rfl

private theorem closedFuture_smul {p : M} {v : TangentSpace S p} {m : ℝ}
    (hm : 0 ≤ m) (hv : v ∈ o.closedFuture p) : m • v ∈ o.closedFuture p := by
  obtain ⟨E, _, _, _, hc, _⟩ := ConeAlgebra.adaptedCoordinates o p
  rw [hc] at hv ⊢
  simpa [norm_smul, abs_of_nonneg hm] using mul_le_mul_of_nonneg_left hv hm

theorem causal_affine : CausalAffine.{u} := by
  intro n M _ S g o c l r m k hlr hm hc d
  have hle {x y : ℝ} (h : x ≤ y) : m * x + k ≤ m * y + k :=
    add_le_add_left (mul_le_mul_of_nonneg_left h hm.le) _
  have hlt {x y : ℝ} (h : x < y) : m * x + k < m * y + k :=
    add_lt_add_left (mul_lt_mul_of_pos_left h hm) _
  have hmap : MapsTo (fun t => m * t + k) (Icc l r) (Icc (m * l + k) (m * r + k)) :=
    fun _ h => ⟨hle h.1, hle h.2⟩
  have hmap' : MapsTo (fun t => m * t + k) (Ioo l r) (Ioo (m * l + k) (m * r + k)) :=
    fun _ h => ⟨hlt h.1, hlt h.2⟩
  have hae := ((affine_qmp hm.ne' k).restrict hmap').ae hc.2.2
  have hd (t : ℝ) : HasDerivAt (fun t => m * t + k) m t := by
    simpa using ((hasDerivAt_id t).const_mul m).add_const k
  refine ⟨⟨hlr, locallyLipschitz_reparam hc.2.1 (affine_lipschitz m k) hmap, ?_⟩, ?_, ?_⟩
  · filter_upwards [hae] with t ht
    have hv := velocity_affine ht.1
    exact ⟨velocity_eq hv ▸ hv, by rw [velocity_eq hv]; exact closedFuture_smul hm.le ht.2⟩
  · unfold lorentzianLength
    calc
      _ = ∫ t in l..r, m * lorentzianSpeed g.toPseudoMetric c (m * t + k) := by
        apply integral_congr_Ioo hlr
        filter_upwards [hae] with t ht
        change lorentzianSpeed g.toPseudoMetric (c ∘ fun s => m * s + k) t = _
        simpa [abs_of_pos hm] using lorentzianSpeed_reparam (g := g) (φ := fun s => m * s + k) ht.1 (hd t)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        exact intervalIntegral.smul_integral_comp_mul_add _ _ _
  · intro h
    calc
      _ = ∫ t in l..r, m * speed h c (m * t + k) := by
        apply integral_congr_Ioo hlr
        filter_upwards [hae] with t ht
        change speed h (c ∘ fun s => m * s + k) t = _
        simpa [abs_of_pos hm] using speed_reparam (φ := fun s => m * s + k) h ht.1 (hd t)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        exact intervalIntegral.smul_integral_comp_mul_add _ _ _
omit [TopologicalSpace M] in
private theorem join_left : EqOn (join c d b) c (Icc a b) :=
  fun _ ht => ite_eq_left ht.2

omit [TopologicalSpace M] in
private theorem join_right {z : ℝ} (hm : c b = d b) : EqOn (join c d b) d (Icc b z) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h, Specs.Geo0702.Causal.ArcRules.join] using hm
  · exact ite_eq_right h.not_ge

private theorem join_continuous {z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) (hm : c b = d b)
    (hc : ContinuousOn c (Icc a b)) (hd : ContinuousOn d (Icc b z)) :
    ContinuousOn (join c d b) (Icc a z) := by
  rw [← Icc_union_Icc_eq_Icc hab hbz]
  exact (hc.congr join_left).union_of_isClosed (hd.congr (join_right hm))
    isClosed_Icc isClosed_Icc

private theorem locallyLipschitz_congr {J : Set ℝ}
    (hc : LocallyLipschitzInChartsOn S c J) (heq : EqOn d c J) :
    LocallyLipschitzInChartsOn S d J := by
  refine ⟨hc.1.congr heq, fun t ht => ?_⟩
  obtain ⟨e, he, hp, U, hU, hm, K, hK⟩ := hc.2 t ht
  refine ⟨e, he, heq ht ▸ hp, U ∩ J, inter_mem hU self_mem_nhdsWithin,
    fun s hs => heq hs.2 ▸ hm hs.1, K, ?_⟩
  intro x hx y hy
  change edist (e (d x)).val (e (d y)).val ≤ _
  rw [heq hx.2, heq hy.2]
  exact hK hx.1 hy.1

private theorem local_lipschitz_in_chart {J : Set ℝ} {t : ℝ}
    (hc : LocallyLipschitzInChartsOn S c J) (ht : t ∈ J)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val) (hp : c t ∈ e.source) :
    ∃ U ∈ 𝓝[J] t, U ⊆ J ∧ MapsTo c U e.source ∧
      ∃ K, LipschitzOnWith K (fun s => (e (c s)).val) U := by
  obtain ⟨d, hd, hpd, V, hV, _, K, hK⟩ := hc.2 t ht
  obtain ⟨W, hW, hpW, F, hF, hrep⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (S.smoothStructure.property.1.2 d hd e he) hpd hp
  have hF' : ContDiffAt ℝ 1 F (d (c t)).val :=
    (hF.contDiffAt (hW.mem_nhds hpW)).of_le (by simp)
  obtain ⟨L, A, hA, hL⟩ := hF'.exists_lipschitzOnWith
  let x (s : ℝ) := (d (c s)).val
  have hx : ContinuousWithinAt x J t :=
    (continuous_subtype_val.continuousAt.comp (d.continuousAt hpd)).comp_continuousWithinAt
      (hc.1 t ht)
  let U := (V ∩ J) ∩ (x ⁻¹' A ∩ {s | F (x s) = (e (c s)).val}) ∩ c ⁻¹' e.source
  have hU : U ∈ 𝓝[J] t := inter_mem
    (inter_mem (inter_mem hV self_mem_nhdsWithin)
      (inter_mem (hx hA) (hrep.comp_tendsto (hc.1 t ht))))
    ((hc.1 t ht) (e.open_source.mem_nhds hp))
  refine ⟨U, hU, fun _ hs => hs.1.1.2, fun _ hs => hs.2, L * K, ?_⟩
  have hlip : LipschitzOnWith (L * K) (F ∘ x) U :=
    hL.comp (hK.mono (fun _ hs => hs.1.1.1)) (fun _ hs => hs.1.2.1)
  intro v hv w hw
  have hb := hlip hv hw
  change edist (F (x v)) (F (x w)) ≤ _ at hb
  rwa [hv.1.2.2, hw.1.2.2] at hb

private theorem lipschitz_union_at {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {U V : Set ℝ} {K L : NNReal} (hu : U ⊆ Iic b) (hv : V ⊆ Ici b)
    (hbu : b ∈ U) (hbv : b ∈ V) (hK : LipschitzOnWith K f U) (hL : LipschitzOnWith L f V) :
    LipschitzOnWith (max K L) f (U ∪ V) := by
  have hKu := (hK.weaken (le_max_left K L)).dist_le_mul
  have hLu := (hL.weaken (le_max_right K L)).dist_le_mul
  have cross {x y : ℝ} (hx : x ∈ U) (hy : y ∈ V) :
      dist (f x) (f y) ≤ (↑(max K L) : ℝ) * dist x y := by
    have hxy : dist x b + dist b y = dist x y := by
      have hx' : x ≤ b := hu hx
      have hy' : b ≤ y := hv hy
      simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx'),
        abs_of_nonpos (sub_nonpos.mpr hy'),
        abs_of_nonpos (sub_nonpos.mpr (hx'.trans hy'))]
      ring
    calc
      _ ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
      _ ≤ _ := by rw [← hxy, mul_add]; exact add_le_add (hKu _ hx _ hbu) (hLu _ hbv _ hy)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hKu _ hx _ hy
  · exact cross hx hy
  · rw [dist_comm (f x), dist_comm x]; exact cross hy hx
  · exact hLu _ hx _ hy

private theorem locallyLipschitz_join {z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) (hm : c b = d b)
    (hc : LocallyLipschitzInChartsOn S c (Icc a b))
    (hd : LocallyLipschitzInChartsOn S d (Icc b z)) :
    LocallyLipschitzInChartsOn S (join c d b) (Icc a z) := by
  let f := join c d b
  have hleft : LocallyLipschitzInChartsOn S f (Icc a b) := locallyLipschitz_congr hc join_left
  have hright : LocallyLipschitzInChartsOn S f (Icc b z) :=
    locallyLipschitz_congr hd (join_right hm)
  refine ⟨join_continuous hab hbz hm hc.1 hd.1, fun t ht => ?_⟩
  rcases lt_trichotomy t b with htb | rfl | hbt
  · rw [← Icc_union_Icc_eq_Icc hab hbz, nhdsWithin_union,
      (notMem_closure_iff_nhdsWithin_eq_bot (s := Icc b z)).mp
        (by rw [isClosed_Icc.closure_eq]; exact fun h => htb.not_ge h.1),
      sup_bot_eq]
    exact hleft.2 t ⟨ht.1, htb.le⟩
  · obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (f t)
    obtain ⟨U, hU, hu, hmu, K, hK⟩ := local_lipschitz_in_chart hleft ⟨hab, le_rfl⟩ e he hp
    obtain ⟨V, hV, hv, hmv, L, hL⟩ := local_lipschitz_in_chart hright ⟨le_rfl, hbz⟩ e he hp
    refine ⟨e, he, hp, U ∪ V, ?_, hmu.union hmv, max K L, ?_⟩
    · rw [← Icc_union_Icc_eq_Icc hab hbz, nhdsWithin_union]
      exact mem_sup.mpr ⟨mem_of_superset hU subset_union_left, mem_of_superset hV subset_union_right⟩
    · exact lipschitz_union_at (fun _ hs => (hu hs).2) (fun _ hs => (hv hs).1)
        (mem_of_mem_nhdsWithin (show t ∈ Icc a t from ⟨hab, le_rfl⟩) hU)
        (mem_of_mem_nhdsWithin (show t ∈ Icc t z from ⟨le_rfl, hbz⟩) hV) hK hL
  · rw [← Icc_union_Icc_eq_Icc hab hbz, nhdsWithin_union,
      (notMem_closure_iff_nhdsWithin_eq_bot (s := Icc a b)).mp
        (by rw [isClosed_Icc.closure_eq]; exact fun h => hbt.not_ge h.2),
      bot_sup_eq]
    exact hright.2 t ⟨hbt.le, ht.2⟩

private theorem causal_velocity_congr {t : ℝ}
    (hc : HasVelocityAt S c t (velocity S c t) ∧ velocity S c t ∈ o.closedFuture (c t))
    (heq : c =ᶠ[𝓝 t] d) :
    HasVelocityAt S d t (velocity S d t) ∧ velocity S d t ∈ o.closedFuture (d t) := by
  have hv := HasVelocityAt.congr hc.1 heq
  rw [velocity_eq hv]
  refine ⟨hv, ?_⟩
  have transport (p q : M) (h : p = q) (v : TangentSpace S p) (hm : v ∈ o.closedFuture p) :
      cast (congrArg (TangentSpace S) h) v ∈ o.closedFuture q := by subst q; exact hm
  exact transport _ _ heq.eq_of_nhds _ hc.2

theorem causal_join : CausalJoin.{u} := by
  intro n M _ S g o c d a b z hc hd hm
  refine ⟨hc.1.trans hd.1, locallyLipschitz_join hc.1 hd.1 hm hc.2.1 hd.2.1, ?_⟩
  have hset : Ioo a z =ᵐ[(volume : Measure ℝ)] Ioo a b ∪ Ioo b z := by
    rw [Ioo_union_Ioo_eq_Ioo_sdiff_singleton hc.1 hd.1]
    have hn : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ ({b} : Set ℝ)ᶜ :=
      ae_iff.mpr (by simp)
    filter_upwards [hn] with t ht
    exact propext ⟨fun h => ⟨h, ht⟩, fun h => h.1⟩
  rw [Measure.restrict_congr_set hset, ae_restrict_union_iff]
  constructor
  · filter_upwards [hc.2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
    exact causal_velocity_congr hv (mem_of_superset (Icc_mem_nhds ht.1 ht.2)
      (fun _ hs => (join_left (d := d) hs).symm))
  · filter_upwards [hd.2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
    exact causal_velocity_congr hv (mem_of_superset (Icc_mem_nhds ht.1 ht.2)
      (fun _ hs => (join_right hm hs).symm))
private noncomputable def fiberNeg (p : M) :
    @Homeomorph (TangentSpace S p) (TangentSpace S p) (fiberTopology S p) (fiberTopology S p) := by
  letI := fiberTopology S p
  let cover := S.smoothStructure.property.1.1 p
  let e := Classical.choose cover
  let he := Classical.choose_spec cover
  let d := (tangentStructure S).fiberCoordinates.equiv e he.1 p he.2
  let f := d.toEquiv.toHomeomorphOfIsInducing (show Topology.IsInducing d from ⟨rfl⟩)
  have h : Continuous (fun v : TangentSpace S p => -v) := by
    convert f.symm.continuous.comp (continuous_neg.comp f.continuous) using 1
    funext v
    change -v = d.symm (-d v)
    rw [← map_neg, LinearEquiv.symm_apply_apply]
  exact ⟨⟨fun v => -v, fun v => -v, fun v => neg_neg v, fun v => neg_neg v⟩, h, h⟩

private theorem totalNeg_continuous :
    @Continuous (TotalSpace S) (TotalSpace S) (tangentStructure S).topology
      (tangentStructure S).topology (fun z => ⟨z.1, -z.2⟩) := by
  let B := tangentStructure S
  let := B.topology
  have hid : IsSmoothMap B.manifold B.manifold (fun z : TotalSpace S => ⟨z.1, z.2⟩) := by
    have h := SmoothManifolds.manifoldContDiff_id ⊤ B.manifold.smoothStructure.val
      B.manifold.smoothStructure.property.1
    have hf : (fun z : TotalSpace S => (⟨z.1, z.2⟩ : TotalSpace S)) = id := by
      funext z
      cases z
      rfl
    rw [hf]
    exact h
  have hs : SmoothScalar B.manifold (fun _ => (-1 : ℝ)) := by
    intro z
    refine ⟨continuousAt_const, ?_⟩
    intro e he hp
    exact ⟨univ, isOpen_univ, trivial, fun _ _ => -1, contDiffOn_const, EventuallyEq.rfl⟩
  have h := (SmoothManifolds.TangentBundle.operations_smooth S B B.manifold
    Sigma.fst Sigma.snd Sigma.snd (fun _ => -1)).2 hid hs
  apply continuous_iff_continuousAt.mpr
  intro z
  have heq : (fun x : TotalSpace S => (⟨x.1, (-1 : ℝ) • x.2⟩ : TotalSpace S)) =
      (fun x => ⟨x.1, -x.2⟩) := by
    funext x
    exact congrArg (Sigma.mk x.1) (neg_one_smul ℝ x.2)
  rw [← heq]
  exact (h z).1

private def reverseOrientation (o : TimeOrientation g) : TimeOrientation g where
  future := o.past
  component p := by
    let := fiberTopology S p
    let N := fiberNeg (S := S) p
    let T : Set (TangentSpace S p) := {v | IsTimelike g.toPseudoMetric v}
    obtain ⟨v, hv, hcomp⟩ := o.component p
    have ht (w : TangentSpace S p) : N w ∈ T ↔ w ∈ T := by
      change IsTimelike g.toPseudoMetric (-w) ↔ IsTimelike g.toPseudoMetric w
      have hsame : g.toPseudoMetric.form p (-w) (-w) = g.toPseudoMetric.form p w w := by
        rw [← neg_one_smul ℝ w]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, neg_one_mul, neg_neg]
      exact and_congr (not_congr (neg_eq_zero (a := w))) (by rw [hsame])
    have himage : N '' T = T := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (ht x).2 hx
      · intro hw
        refine ⟨-w, (ht w).2 hw, ?_⟩
        exact neg_neg w
    refine ⟨-v, (ht v).2 hv, ?_⟩
    change o.past p = connectedComponentIn T (N v)
    rw [← himage, ← N.image_connectedComponentIn (show v ∈ T from hv)]
    rw [← show o.future p = connectedComponentIn T v from hcomp]
    ext w
    change -w ∈ o.future p ↔ w ∈ N '' o.future p
    constructor
    · exact fun hw => ⟨-w, hw, neg_neg w⟩
    · rintro ⟨x, hx, h⟩
      have hh : x = -w := by change -x = w at h; exact (neg_neg x).symm.trans (congrArg (fun y : TangentSpace S p => -y) h)
      exact hh ▸ hx
  open_future := by
    let := (tangentStructure S).topology
    exact o.open_future.preimage totalNeg_continuous

private theorem reverse_closedFuture {p : M} {v : TangentSpace S p}
    (hv : v ∈ o.closedFuture p) : -v ∈ (reverseOrientation o).closedFuture p := by
  let := fiberTopology S p
  let N := fiberNeg (S := S) p
  have heq : N ⁻¹' o.future p = o.past p := rfl
  change N v ∈ closure (o.past p)
  rw [← heq, ← N.preimage_closure]
  change -(-v) ∈ closure (o.future p)
  exact (neg_neg v).symm ▸ hv

theorem causal_reverse : CausalReverse.{u} := by
  intro n M _ S g o
  refine ⟨reverseOrientation o, fun _ => rfl, ?_⟩
  intro c a b hc d
  let φ (t : ℝ) := a + b - t
  have heq : φ = (fun t => -1 * t + (a + b)) := by funext t; dsimp [φ]; ring
  have hd (t : ℝ) : HasDerivAt φ (-1) t := by
    have h : HasDerivAt (fun s : ℝ => a + b - s) (0 - 1) t :=
      (hasDerivAt_const t (a + b)).sub (hasDerivAt_id t)
    rwa [zero_sub] at h
  have hmap : MapsTo φ (Icc a b) (Icc a b) :=
    fun t ht => ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1]⟩
  have hmap' : MapsTo φ (Ioo a b) (Ioo a b) :=
    fun t ht => ⟨by dsimp [φ]; linarith [ht.2], by dsimp [φ]; linarith [ht.1]⟩
  have hq : QuasiMeasurePreserving φ volume volume := by
    rw [heq]
    exact affine_qmp (m := -1) (by norm_num) (a + b)
  have hae := (hq.restrict hmap').ae hc.2.2
  have hlip : LipschitzWith ⟨|(-1 : ℝ)|, abs_nonneg _⟩ φ := by
    rw [heq]
    exact affine_lipschitz (-1) (a + b)
  refine ⟨⟨hc.1, locallyLipschitz_reparam hc.2.1 hlip hmap, ?_⟩, ?_, ?_⟩
  · filter_upwards [hae] with t ht
    have hv : HasVelocityAt S d t (-velocity S c (φ t)) := by
      change HasVelocityAt S (c ∘ φ) t (-velocity S c (φ t))
      rw [← neg_one_smul ℝ (velocity S c (φ t))]
      exact HasVelocityAt.reparam ht.1 (hd t)
    rw [velocity_eq hv]
    exact ⟨hv, reverse_closedFuture ht.2⟩
  · unfold lorentzianLength
    calc
      _ = ∫ t in a..b, lorentzianSpeed g.toPseudoMetric c (φ t) := by
        apply integral_congr_Ioo hc.1
        filter_upwards [hae] with t ht
        change lorentzianSpeed g.toPseudoMetric (c ∘ φ) t = _
        simpa only [abs_neg, abs_one, one_mul] using lorentzianSpeed_reparam
          (g := g) ht.1 (hd t)
      _ = _ := by
        dsimp [φ]
        rw [intervalIntegral.integral_comp_sub_left]
        congr 1 <;> ring
  · intro h
    calc
      _ = ∫ t in a..b, speed h c (φ t) := by
        apply integral_congr_Ioo hc.1
        filter_upwards [hae] with t ht
        change speed h (c ∘ φ) t = _
        simpa only [abs_neg, abs_one, one_mul] using speed_reparam h ht.1 (hd t)
      _ = _ := by
        dsimp [φ]
        rw [intervalIntegral.integral_comp_sub_left]
        congr 1 <;> ring
omit [TopologicalSpace M] in
private theorem finite_join {P : (ℝ → M) → ℝ → ℝ → Prop}
    (hpoint : ∀ x t, P (fun _ => x) t t)
    (hjoin : ∀ {c d a b z}, P c a b → P d b z → c b = d b → P (join c d b) a z)
    {k : ℕ} (node : Fin (k + 1) → ℝ) (p : Fin (k + 1) → M) (c : Fin k → ℝ → M)
    (hn : Monotone node)
    (hc : ∀ i : Fin k, P (c i) (node i.castSucc) (node i.succ))
    (hp : ∀ i : Fin k, c i (node i.castSucc) = p i.castSucc ∧ c i (node i.succ) = p i.succ) :
    ∃ d : ℝ → M, P d (node 0) (node (Fin.last k)) ∧
      d (node 0) = p 0 ∧ d (node (Fin.last k)) = p (Fin.last k) ∧
      ∀ i : Fin k, EqOn d (c i) (Icc (node i.castSucc) (node i.succ)) := by
  have initial_pieces (j : ℕ) (hj : j ≤ k) :
      ∃ d : ℝ → M, P d (node 0) (node ⟨j, Nat.lt_succ_of_le hj⟩) ∧
        d (node 0) = p 0 ∧ d (node ⟨j, Nat.lt_succ_of_le hj⟩) = p ⟨j, Nat.lt_succ_of_le hj⟩ ∧
        ∀ i : Fin k, i.val < j → EqOn d (c i) (Icc (node i.castSucc) (node i.succ)) := by
    induction j with
    | zero =>
      exact ⟨fun _ => p 0, hpoint _ _, rfl, rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | succ j ih =>
      let i : Fin k := ⟨j, hj⟩
      obtain ⟨d, hd, h0, hlast, he⟩ := ih (Nat.le_of_succ_le hj)
      have hm : d (node i.castSucc) = c i (node i.castSucc) := hlast.trans (hp i).1.symm
      have hL : EqOn (join d (c i) (node i.castSucc)) d (Icc (node 0) (node i.castSucc)) :=
        join_left
      have hR : EqOn (join d (c i) (node i.castSucc)) (c i)
          (Icc (node i.castSucc) (node i.succ)) := join_right hm
      refine ⟨_, hjoin hd (hc i) hm, (hL ⟨le_rfl, hn (Fin.zero_le _)⟩).trans h0,
        (hR ⟨hn (Fin.castSucc_le_succ i), le_rfl⟩).trans (hp i).2, ?_⟩
      intro v hv
      rcases (Nat.le_of_lt_succ hv).lt_or_eq with hlt | heq
      · exact (hL.mono (Icc_subset_Icc (hn (Fin.zero_le _)) (hn (by exact hlt)))).trans (he v hlt)
      · have hh : v = i := Fin.ext heq
        subst v
        exact hR
  obtain ⟨d, hd, h0, he, h⟩ := initial_pieces k le_rfl
  exact ⟨d, hd, h0, he, fun i => h i i.isLt⟩

private theorem locallyLipschitz_const (p : M) (J : Set ℝ) :
    LocallyLipschitzInChartsOn S (fun _ => p) J := by
  refine ⟨continuousOn_const, fun t ht => ?_⟩
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  refine ⟨e, he, hp, J, self_mem_nhdsWithin, fun _ _ => hp, 0, ?_⟩
  intro x hx y hy
  simp

theorem causal_finite_join : CausalFiniteJoin.{u} := by
  intro n M _ S g o k node p c hn hc hp
  apply finite_join (P := IsFutureCausalOn o) ?_ (@causal_join n M _ S g o) node p c hn hc hp
  intro x t
  refine ⟨le_rfl, locallyLipschitz_const x _, ?_⟩
  simp
open SmoothManifolds.PathIntegrationData (Subdivision SmoothOnInterval sideAt)
open SmoothManifolds.PathIntegration
  (add_tendsto_interval curveRepresents_congr smoothOnInterval_congr represented_hasDerivAt
    sub_mapsTo_side smoothOnInterval_comp)
open SmoothManifolds.PathIntegration.Subdivision
  (point_mem start_lt_end append_point_left append_point_right exists_piece_containing
    ofFinset ofFinset_avoids)

private def TimelikePiece (o : TimeOrientation g) (c : ℝ → M) (a b : ℝ) : Prop :=
  SmoothOnInterval S c a b ∧ ∀ t ∈ Icc a b,
    ∃ v ∈ o.future (c t), CurveRepresentsDerivation S (c t)
      (sideAt a b t) (fun h => c (t + h)) v

private theorem timelike_piece_congr (hab : a < b)
    (hc : TimelikePiece o c a b) (he : EqOn d c (Icc a b)) :
    TimelikePiece o d a b := by
  refine ⟨smoothOnInterval_congr S c d hc.1 he, fun t ht => ?_⟩
  rw [he ht]
  obtain ⟨v, hv, hrep⟩ := hc.2 t ht
  refine ⟨v, hv, (curveRepresents_congr S (c t) (sideAt a b t) _ _ ?_ ?_ v).mp hrep⟩
  · exact he.eventuallyEq_nhdsWithin.comp_tendsto (add_tendsto_interval hab ht)
  · simpa only [add_zero] using he ht

private theorem timelike_congr (hc : IsFutureTimelikeOn o c a b) (he : EqOn d c (Icc a b)) :
    IsFutureTimelikeOn o d a b := by
  obtain ⟨hab, hcont, s, hs⟩ := hc
  exact ⟨hab, hcont.congr he, s, fun j hj =>
    timelike_piece_congr (start_lt_end s hj) (hs j hj)
      (he.mono (Icc_subset_Icc (point_mem s hj.le).1
        (point_mem s hj).2))⟩

theorem timelike_join : TimelikeJoin.{u} := by
  intro n M _ S g o c d a b z hc hd hm
  obtain ⟨hab, hcc, s, hs⟩ := hc
  obtain ⟨hbz, hdd, t, ht⟩ := hd
  refine ⟨hab.trans hbz, join_continuous hab.le hbz.le hm hcc hdd, SmoothManifolds.PathIntegration.Subdivision.append s t, ?_⟩
  intro i hi
  change i < s.count + t.count at hi
  by_cases his : i < s.count
  · rw [append_point_left s t his.le, append_point_left s t his]
    exact timelike_piece_congr (start_lt_end s his) (hs i his)
      (join_left.mono (Icc_subset_Icc (point_mem s his.le).1
        (point_mem s his).2))
  · have hit : i - s.count < t.count := by omega
    rw [append_point_right s t (by omega),
      append_point_right s t (i := i + 1) (by omega),
      show i + 1 - s.count = i - s.count + 1 by omega]
    exact timelike_piece_congr (start_lt_end t hit) (ht _ hit)
      ((join_right hm).mono (Icc_subset_Icc (point_mem t hit.le).1
        (point_mem t hit).2))

theorem timelike_finite_join : TimelikeFiniteJoin.{u} := by
  intro n M _ S g o k node p c hn hc hp
  let P (f : ℝ → M) (x y : ℝ) := x = y ∨ IsFutureTimelikeOn o f x y
  have hj {f j : ℝ → M} {x y z : ℝ} (hf : P f x y) (hh : P j y z) (hm : f y = j y) :
      P (join f j y) x z := by
    rcases hf with rfl | hf <;> rcases hh with rfl | hh
    · exact Or.inl rfl
    · exact Or.inr (timelike_congr hh (join_right hm))
    · exact Or.inr (timelike_congr hf join_left)
    · exact Or.inr (timelike_join hf hh hm)
  obtain ⟨d, hd, h0, hlast, he⟩ := finite_join (P := P) (fun _ _ => Or.inl rfl)
    @hj node p c hn.monotone (fun i => Or.inr (hc i)) hp
  exact ⟨d, hd.resolve_left (hn Fin.last_pos).ne, h0, hlast, he⟩

private theorem smoothPiece_locallyLipschitz (hab : a < b) (hc : SmoothOnInterval S c a b) :
    LocallyLipschitzInChartsOn S c (Icc a b) := by
  refine ⟨hc.2.1, fun t ht => ?_⟩
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
  obtain ⟨U, hU, h0U, F, hF, heq⟩ := (hc.2.2 t ht hab).2.2 e he hp
  have hF' : ContDiffAt ℝ 1 F 0 := (hF.contDiffAt (hU.mem_nhds h0U)).of_le (by simp)
  obtain ⟨K, V, hV, hK⟩ := hF'.exists_lipschitzOnWith
  let φ (s : ℝ) := s - t
  have hφ : Tendsto φ (𝓝[Icc a b] t) (𝓝[curveParameterSet (sideAt a b t)] 0) := by
    have h := ((show Continuous φ from continuous_id.sub continuous_const).continuousWithinAt
      (s := Icc a b) (x := t)).tendsto_nhdsWithin (sub_mapsTo_side ht)
    have h0 : φ t = 0 := sub_self t
    rwa [h0] at h
  have heq' : (fun s => (e (c s)).val) =ᶠ[𝓝[Icc a b] t] F ∘ φ := by
    simpa [φ, Function.comp_def] using heq.comp_tendsto hφ
  let W := φ ⁻¹' V ∩ {s | (e (c s)).val = F (φ s)} ∩ c ⁻¹' e.source
  have hW : W ∈ 𝓝[Icc a b] t :=
    inter_mem (inter_mem (hφ (nhdsWithin_le_nhds hV)) heq')
      ((hc.2.1 t ht) (e.open_source.mem_nhds hp))
  refine ⟨e, he, hp, W, hW, fun _ hs => hs.2, K, ?_⟩
  have hL : LipschitzWith 1 φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq, φ]
  have hKW : LipschitzOnWith (K * 1) (F ∘ φ) W :=
    hK.comp hL.lipschitzOnWith (fun _ hs => hs.1.1)
  intro x hx y hy
  have h := hKW hx hy
  change edist (F (φ x)) (F (φ y)) ≤ _ at h
  change edist (e (c x)).val (e (c y)).val ≤ _
  rw [hx.1.2, hy.1.2]
  simpa only [mul_one] using h

private theorem timelike_piece_velocity (hc : TimelikePiece o c a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasVelocityAt S c t (velocity S c t) ∧ velocity S c t ∈ o.future (c t) := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
  obtain ⟨v, hv, hrep⟩ := hc.2 t (Ioo_subset_Icc_self ht)
  have hrep' : CurveRepresentsDerivation S (c t) .twoSided (fun h => c (t+h)) v := by
    simpa only [sideAt, ite_eq_right (ne_of_gt ht.1), ite_eq_right (ne_of_lt ht.2)] using hrep
  have hvel : HasVelocityAt S c t v := by
    refine ⟨(hc.1.2.1 t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2),
      e, he, hp, hasDerivAt_pi.mpr (fun i => ?_)⟩
    obtain ⟨xs, hxs, hx⟩ := (tangentStructure S).fiberCoordinates.isCoordinates e he (c t) hp
    rw [hx]
    exact represented_hasDerivAt S c t v hrep' (xs i) _ (hxs i).symm
  rw [velocity_eq hvel]
  exact ⟨hvel, hv⟩

private theorem timelike_piece_causal (hab : a < b) (hc : TimelikePiece o c a b) :
    IsFutureCausalOn o c a b := by
  refine ⟨hab.le, smoothPiece_locallyLipschitz hab hc.1, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hv := timelike_piece_velocity hc ht
  exact ⟨hv.1, @subset_closure _ (fiberTopology S (c t)) _ _ hv.2⟩

theorem timelike_positive_length : TimelikePositiveLength.{u} := by
  intro n M _ S g o c a b hc
  obtain ⟨hab, hcont, s, hs⟩ := hc
  have hprefix (j : ℕ) (hj : j ≤ s.count) : IsFutureCausalOn o c a (s.point j) := by
    induction j with
    | zero =>
      rw [s.first]
      refine ⟨le_rfl, ?_, by simp⟩
      rw [Icc_self]
      exact locallyLipschitz_congr (locallyLipschitz_const (c a) {a})
        (fun t ht => by rw [mem_singleton_iff.mp ht])
    | succ j ih =>
      have hcj := timelike_piece_causal (start_lt_end s hj) (hs j hj)
      have hjoint := causal_join (ih (Nat.le_of_succ_le hj)) hcj rfl
      have heq : join c c (s.point j) = c := by
        funext t
        simp [Specs.Geo0702.Causal.ArcRules.join]
      rwa [heq] at hjoint
  have hcausal : IsFutureCausalOn o c a b := s.last ▸ hprefix s.count le_rfl
  refine ⟨hcausal, ?_⟩
  have hcount : 0 < s.count := by
    by_contra! hn
    have he := s.last
    rw [Nat.eq_zero_of_le_zero hn, s.first] at he
    exact hab.ne he
  have hspos := start_lt_end s hcount
  have hint := (speeds_intervalIntegrable hcausal.1 hcausal.2.1).2 g
  rw [lorentzianLength, intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (show ∀ x, 0 ≤ lorentzianSpeed g.toPseudoMetric c x
      from fun _ => Real.sqrt_nonneg _)) hint]
  refine ⟨hab, lt_of_lt_of_le ?_ (measure_mono (show Ioo (s.point 0) (s.point 1) ⊆ _ from ?_))⟩
  · rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hspos
  · intro t ht
    have hv := (timelike_piece_velocity (hs 0 hcount) ht).2
    obtain ⟨v, _, he⟩ := o.component (c t)
    have hh : IsTimelike g.toPseudoMetric (velocity S c t) :=
      @connectedComponentIn_subset _ (fiberTopology S (c t)) _ v _ (he ▸ hv)
    exact ⟨(Real.sqrt_pos.2 (neg_pos.2 hh.2)).ne',
      ⟨s.first ▸ ht.1, ht.2.le.trans (point_mem s hcount).2⟩⟩

/-- An affine map of closed pieces sends each relevant one-sided parameter
direction into the source piece's one-sided parameter domain. -/
private theorem affine_side_maps {m k t : ℝ} (hlr : l < r) (hm : m ≠ 0)
    (ht : t ∈ Icc l r) (hmap : MapsTo (fun s => m * s + k) (Icc l r) (Icc a b)) :
    MapsTo (fun h => m * h) (curveParameterSet (sideAt l r t))
      (curveParameterSet (sideAt a b (m * t + k))) := by
  have hl := hmap (show l ∈ Icc l r from ⟨le_rfl, hlr.le⟩)
  have hr := hmap (show r ∈ Icc l r from ⟨hlr.le, le_rfl⟩)
  intro h hh
  rcases lt_or_gt_of_ne hm with hm | hm
  · by_cases ha : m * t + k = a
    · have htr : t = r := by
        by_contra hh'
        have hlt := lt_of_le_of_ne ht.2 hh'
        have hle := mul_lt_mul_of_neg_left hlt hm
        linarith [hr.1]
      have htl : t ≠ l := htr ▸ hlr.ne'
      simp only [sideAt, ite_eq_right htl, ite_eq_left htr, curveParameterSet, mem_Iic] at hh
      simp only [sideAt, ite_eq_left ha, curveParameterSet, mem_Ici]
      exact mul_nonneg_of_nonpos_of_nonpos hm.le hh
    · by_cases hb : m * t + k = b
      · have htl : t = l := by
          by_contra hh'
          have hlt : l < t := lt_of_le_of_ne ht.1 (Ne.symm hh')
          have hle := mul_lt_mul_of_neg_left hlt hm
          linarith [hl.2]
        simp only [sideAt, ite_eq_left htl, curveParameterSet, mem_Ici] at hh
        simp only [sideAt, ite_eq_right ha, ite_eq_left hb, curveParameterSet, mem_Iic]
        exact mul_nonpos_of_nonpos_of_nonneg hm.le hh
      · simp [sideAt, ha, hb, curveParameterSet]
  · by_cases ha : m * t + k = a
    · have htl : t = l := by
        by_contra hh'
        have hlt : l < t := lt_of_le_of_ne ht.1 (Ne.symm hh')
        have hle := mul_lt_mul_of_pos_left hlt hm
        linarith [hl.1]
      simp only [sideAt, ite_eq_left htl, curveParameterSet, mem_Ici] at hh
      simp only [sideAt, ite_eq_left ha, curveParameterSet, mem_Ici]
      exact mul_nonneg hm.le hh
    · by_cases hb : m * t + k = b
      · have htr : t = r := by
          by_contra hh'
          have hlt : t < r := lt_of_le_of_ne ht.2 hh'
          have hle := mul_lt_mul_of_pos_left hlt hm
          linarith [hr.2]
        have htl : t ≠ l := htr ▸ hlr.ne'
        simp only [sideAt, ite_eq_right htl, ite_eq_left htr, curveParameterSet, mem_Iic] at hh
        simp only [sideAt, ite_eq_right ha, ite_eq_left hb, curveParameterSet, mem_Iic]
        exact mul_nonpos_of_nonneg_of_nonpos hm.le hh
      · simp [sideAt, ha, hb, curveParameterSet]

private theorem timelike_piece_affine {op : TimeOrientation g} {m k : ℝ}
    (hlr : l < r) (hm : m ≠ 0)
    (hc : TimelikePiece o c a b)
    (hmap : MapsTo (fun t => m * t + k) (Icc l r) (Icc a b))
    (hcone : ∀ p (v : TangentSpace S p), v ∈ o.future p → m • v ∈ op.future p) :
    TimelikePiece op (fun t => c (m * t + k)) l r := by
  let φ (t : ℝ) := m * t + k
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hsm : SmoothOnInterval S (c ∘ φ) l r :=
    smoothOnInterval_comp S c φ hc.1
      ⟨hlr.le, fun _ _ => ⟨univ, isOpen_univ, trivial, φ, hφ.contDiffOn, fun _ _ => rfl⟩⟩ hmap
  refine ⟨hsm, fun t ht => ?_⟩
  obtain ⟨v, hv, hrep⟩ := hc.2 (φ t) (hmap ht)
  refine ⟨m • v, hcone _ _ hv, hsm.2.2 t ht hlr, ?_⟩
  intro germ f hf
  have hd := hrep.2 germ f hf
  have hscale : HasDerivWithinAt (fun h : ℝ => m * h) m (curveParameterSet (sideAt l r t)) 0 := by
    have h : HasDerivAt (fun h : ℝ => m * h) (m * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul m
    exact (mul_one m ▸ h).hasDerivWithinAt
  have hmap' := affine_side_maps hlr hm ht hmap
  have hder := hd.scomp_of_eq 0 hscale hmap' (mul_zero m).symm
  convert hder using 1
  · funext h
    change f (c (m * (t + h) + k)) = f (c (m * t + k + m * h))
    congr 2
    ring

private theorem future_smul {p : M} {v : TangentSpace S p} {m : ℝ}
    (hm : 0 < m) (hv : v ∈ o.future p) : m • v ∈ o.future p := by
  obtain ⟨E, _, hc, _⟩ := ConeAlgebra.adaptedCoordinates o p
  rw [hc] at hv ⊢
  simpa [norm_smul, abs_of_pos hm] using mul_lt_mul_of_pos_left hv hm

theorem timelike_affine : TimelikeAffine.{u} := by
  intro n M _ S g o c l r m k hlr hm hc
  obtain ⟨_, hcont, s, hs⟩ := hc
  let point (j : ℕ) := (s.point j - k) / m
  have hp (j : ℕ) : m * point j + k = s.point j := by
    dsimp [point]
    field_simp
    ring
  let t : Subdivision l r := ⟨s.count, point,
    by dsimp [point]; rw [s.first]; field_simp; ring,
    by dsimp [point]; rw [s.last]; field_simp; ring,
    fun i hi j hj hij =>
      div_lt_div_of_pos_right (sub_lt_sub_right (s.increasing hi hj hij) k) hm⟩
  have hmap : MapsTo (fun x => m * x + k) (Icc l r) (Icc (m*l+k) (m*r+k)) :=
    fun x hx => ⟨by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hx.1)],
      by nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hx.2)]⟩
  refine ⟨hlr, hcont.comp (continuous_const.mul continuous_id |>.add continuous_const).continuousOn hmap,
    t, fun j hj => ?_⟩
  apply timelike_piece_affine (start_lt_end t hj) hm.ne' (hs j hj)
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← hp j]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hx.1 hm.le) _
    · rw [← hp (j+1)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hx.2 hm.le) _
  · exact fun _ _ => future_smul hm

theorem timelike_reverse : TimelikeReverse.{u} := by
  intro n M _ S g o op hop c a b hc
  obtain ⟨hab, hcont, s, hs⟩ := hc
  let q := a + b
  let t := SmoothManifolds.PathIntegration.Subdivision.reflect s q
  have hleft : q - b = a := by dsimp [q]; ring
  have hright : q - a = b := by dsimp [q]; ring
  have heq : (fun x => c (q - x)) = (fun x => c (-1 * x + q)) := by
    funext x
    congr 1
    ring
  refine ⟨hab, hcont.comp (continuous_const.sub continuous_id).continuousOn
    (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩), ?_⟩
  suffices ∃ t' : Subdivision (q - b) (q - a), ∀ j < t'.count,
    TimelikePiece op (fun x => c (q - x)) (t'.point j) (t'.point (j + 1)) by
    rwa [hleft, hright] at this
  refine ⟨t, fun j hj => ?_⟩
  have hj' : j < s.count := hj
  let i := s.count - (j+1)
  have hi : i < s.count := by dsimp [i]; omega
  have hi' : i + 1 = s.count - j := by dsimp [i]; omega
  have hstart : t.point j = q - s.point (i + 1) := by rw [hi']; rfl
  have hend : t.point (j+1) = q - s.point i := rfl
  rw [heq]
  apply timelike_piece_affine (start_lt_end t hj) (by norm_num) (hs i hi)
  · intro x hx
    rw [hstart, hend] at hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro p v hv
    rw [hop p, neg_one_smul ℝ v]
    change -(-v) ∈ o.future p
    exact (neg_neg v).symm ▸ hv

theorem timelike_restrict : TimelikeRestrict.{u} := by
  classical
  intro n M _ S g o c a b l r hc hl hlr hr
  obtain ⟨_, hcont, s, hs⟩ := hc
  let F : Finset ℝ := insert l (insert r
    (((Finset.range (s.count + 1)).image s.point).filter (fun x => x ∈ Icc l r)))
  have hlF : l ∈ F := Finset.mem_insert_self _ _
  have hrF : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hF : ∀ x ∈ F, x ∈ Icc l r := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | rfl | ⟨_, hx⟩
    · exact ⟨le_rfl, hlr.le⟩
    · exact ⟨hlr.le, le_rfl⟩
    · exact hx
  let t := ofFinset F hlF hrF hF
  refine ⟨hlr, hcont.mono (Icc_subset_Icc hl hr), t, fun j hj => ?_⟩
  have hxy := start_lt_end t hj
  have hx := point_mem t hj.le
  have hy := point_mem t hj
  obtain ⟨i, hi, hix, hyi⟩ := exists_piece_containing
    s hxy (hl.trans hx.1) (hy.2.trans hr) (fun i hi hint => by
      apply ofFinset_avoids F hlF hrF hF hj (s.point i) _ hint
      apply Finset.mem_insert_of_mem
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨i, Finset.mem_range.mpr (by omega), rfl⟩,
        ⟨hx.1.trans hint.1.le, hint.2.le.trans hy.2⟩⟩)
  have hmap : MapsTo (fun x : ℝ => 1 * x + 0)
      (Icc (t.point j) (t.point (j+1))) (Icc (s.point i) (s.point (i+1))) := by
    intro x hx
    simpa only [one_mul, add_zero] using Icc_subset_Icc hix hyi hx
  have hp := timelike_piece_affine hxy one_ne_zero (hs i hi) hmap (op := o) (fun _ v hv => by simpa only [one_smul] using hv)
  change TimelikePiece o c (t.point j) (t.point (j+1))
  exact (show (fun x => c (1 * x + 0)) = c by
    funext x
    simp only [one_mul, add_zero]) ▸ hp
end Geo0702.Causal
