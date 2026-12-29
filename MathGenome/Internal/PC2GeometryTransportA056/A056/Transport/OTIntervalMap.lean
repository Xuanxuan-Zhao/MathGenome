import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRealLine
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalMap
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace A056.OT.IntervalMap
variable {μ ν : ProbabilityMeasure ℝ} {f g : ℝ → ℝ} {a b c d m M n N : ℝ}

lemma Density.ac (h : Density μ f a b m M) : (μ : Measure ℝ) ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [← measureReal_eq_zero_iff, h.2.2.2.2 s hs,
    setIntegral_measure_zero _ (measure_mono_null inter_subset_left hz)]

lemma Density.supported (h : Density μ f a b m M) :
    ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc a b := by
  change (μ : Measure ℝ) (Icc a b)ᶜ = 0
  rw [← measureReal_eq_zero_iff, h.2.2.2.2 _ measurableSet_Icc.compl]
  simp

lemma Density.bounds (h : Density μ f a b m M) {s : Set ℝ} (hs : MeasurableSet s)
    (sub : s ⊆ Icc a b) :
    m * volume.real s ≤ (μ : Measure ℝ).real s ∧
    (μ : Measure ℝ).real s ≤ M * volume.real s := by
  have hb := ae_restrict_of_ae_restrict_of_subset sub h.2.2.2.1
  have hi := h.2.2.1.mono_set sub
  have hf : volume s ≠ ∞ := measure_ne_top_of_subset sub (measure_Icc_lt_top (a := a) (b := b)).ne
  rw [h.2.2.2.2 s hs, inter_eq_self_of_subset_left sub]
  constructor
  · simpa [setIntegral_const, smul_eq_mul, mul_comm] using
      MeasureTheory.integral_mono_ae (integrableOn_const hf (C := m)) hi (hb.mono fun _ hx => hx.1)
  · simpa [setIntegral_const, smul_eq_mul, mul_comm] using
      MeasureTheory.integral_mono_ae hi (integrableOn_const hf (C := M)) (hb.mono fun _ hx => hx.2)

lemma monoCDF (μ : ProbabilityMeasure ℝ) : Monotone (cumulative μ) :=
  fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

lemma unitCDF (μ : ProbabilityMeasure ℝ) (x : ℝ) : cumulative μ x ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, by simp [cumulative]⟩

lemma Density.ends (h : Density μ f a b m M) :
    cumulative μ a = 0 ∧ cumulative μ b = 1 := by
  unfold cumulative
  constructor
  · rw [h.2.2.2.2 _ measurableSet_Iic]
    have he : Iic a ∩ Icc a b = {a} := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff]
      exact ⟨fun hx => le_antisymm hx.1 hx.2.1, by rintro rfl; exact ⟨le_rfl, le_rfl, h.1.le⟩⟩
    simp [he]
  · have he : Iic b =ᵐ[(μ : Measure ℝ)] univ :=
      eventuallyEqSet_univ.mpr (h.supported.mono fun _ hx => hx.2)
    rw [measureReal_congr he]
    simp

lemma diffCDF (μ : ProbabilityMeasure ℝ) {x y : ℝ} (h : x ≤ y) :
    cumulative μ y - cumulative μ x = (μ : Measure ℝ).real (Ioc x y) := by
  have he : Iic y \ Iic x = Ioc x y := by ext; simp [and_comm]
  rw [← he, measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]
  rfl

lemma Density.localBounds (h : Density μ f a b m M) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    m * (y-x) ≤ cumulative μ y - cumulative μ x ∧
    cumulative μ y - cumulative μ x ≤ M * (y-x) := by
  rw [diffCDF μ hxy]
  simpa [Real.volume_real_Ioc, hxy] using h.bounds measurableSet_Ioc
    (show Ioc x y ⊆ Icc a b from fun _ hz => ⟨hx.1.trans hz.1.le, hz.2.trans hy.2⟩)

lemma Density.upperPos (h : Density μ f a b m M) : 0 < M := by
  have H := (h.localBounds (left_mem_Icc.mpr h.1.le) (right_mem_Icc.mpr h.1.le) h.1.le).2
  rw [h.ends.1, h.ends.2] at H
  exact pos_of_mul_pos_left (by linarith : 0 < M * (b-a)) (sub_nonneg.mpr h.1.le)

lemma continuous_of_upper {T : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K) (ht : Monotone T)
    (hu : ∀ x y, x ≤ y → T y - T x ≤ K * (y-x)) : Continuous T := by
  have H : LipschitzWith ⟨K,hk⟩ T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    wlog h : y ≤ x generalizing x y
    · rw [dist_comm, dist_comm x]
      exact this y x (le_of_not_ge h)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ht h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hu y x h
  exact H.continuous

lemma Density.upper (h : Density μ f a b m M) (x y : ℝ) (hxy : x ≤ y) :
    cumulative μ y - cumulative μ x ≤ M * (y-x) := by
  rw [diffCDF μ hxy]
  have he : Ioc x y =ᵐ[(μ : Measure ℝ)] Ioc x y ∩ Icc a b := by
    filter_upwards [h.supported] with z hz
    exact propext (show z ∈ Ioc x y ↔ z ∈ Ioc x y ∧ z ∈ Icc a b by simp [hz])
  rw [measureReal_congr he, ← Real.volume_real_Ioc_of_le hxy]
  exact (h.bounds (measurableSet_Ioc.inter measurableSet_Icc) inter_subset_right).2.trans
    (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne) h.upperPos.le)

lemma Density.regular (h : Density μ f a b m M) : Regular μ a b := by
  have hc := continuous_of_upper h.upperPos.le (monoCDF μ) h.upper
  have hs : StrictMonoOn (cumulative μ) (Icc a b) := by
    intro x hx y hy hxy
    exact sub_pos.mp ((mul_pos h.2.1 (sub_pos.mpr hxy)).trans_le (h.localBounds hx hy hxy.le).1)
  refine ⟨hc, hs, ⟨fun x _ => unitCDF μ x, hs.injOn, ?_⟩, h.ends⟩
  have hi := intermediate_value_Icc h.1.le hc.continuousOn
  rw [h.ends.1, h.ends.2] at hi
  exact hi

lemma Density.second (h : Density μ f a b m M) :
    Integrable (fun x => ‖x‖ ^ 2) (μ : Measure ℝ) := by
  have hi : IntegrableOn (fun x : ℝ => ‖x‖ ^ 2) (Icc a b) (μ : Measure ℝ) :=
    (continuous_id.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h.supported] using hi

lemma Density.moment (h : Density μ f a b m M) : HasFiniteMoment 2 μ := by
  apply (realMomentIff (by norm_num : (1 : ℝ) ≤ 2) μ).mpr
  simpa [Real.norm_eq_abs] using h.second

lemma push {T : ℝ → ℝ} (h : Density μ f a b m M) (k : Density ν g c d n N)
    (ht : Continuous T) (hs : StrictMonoOn T (Icc a b))
    (sur : SurjOn T (Icc a b) (Icc c d))
    (eq : ∀ x, T x ∈ Icc c d ∧ cumulative ν (T x) = cumulative μ x) :
    IsTransportMap μ ν T := by
  refine ⟨ht.measurable, ProbabilityMeasure.toMeasure_injective ?_⟩
  rw [ProbabilityMeasure.toMeasure_map]
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply ht.measurable measurableSet_Iic]
  by_cases hy : y ∈ Icc c d
  · obtain ⟨x,hx,rfl⟩ := sur hy
    have he : T ⁻¹' Iic (T x) =ᵐ[(μ : Measure ℝ)] Iic x := by
      filter_upwards [h.supported] with z hz
      exact propext (hs.le_iff_le hz hx)
    rw [measure_congr he]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (eq x).2.symm
  · by_cases hc : c ≤ y
    · have hd : d ≤ y := le_of_not_ge fun hdy => hy ⟨hc,hdy⟩
      have he : T ⁻¹' Iic y = univ := eq_univ_of_forall fun z => (eq z).1.2.trans hd
      have he' : Iic y =ᵐ[(ν : Measure ℝ)] univ :=
        eventuallyEqSet_univ.mpr (k.supported.mono fun _ hz => hz.2.trans hd)
      rw [he, measure_congr he', measure_univ, measure_univ]
    · have he : T ⁻¹' Iic y = ∅ := eq_empty_of_forall_notMem fun z hz =>
        hc ((eq z).1.1.trans hz)
      rw [he, measure_empty]
      exact (measure_mono_null (show Iic y ⊆ (Icc c d)ᶜ from fun z hz hmem =>
        hc (hmem.1.trans hz)) (show (ν : Measure ℝ) (Icc c d)ᶜ = 0 from k.supported)).symm

open OTPotential

lemma contact {u T : ℝ → ℝ} (hc : ConvexOn ℝ univ u)
    (hd : ∀ x, HasDerivAt u (T x) x) (x : ℝ) :
    T x ∈ subdifferential (fun t => ↑(u t)) x := by
  refine ⟨⟨by simp, by simp⟩, fun y => ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.inner_apply]
  rcases lt_trichotomy x y with h|rfl|h
  · have H := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h (hd x)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at H
    linarith
  · simp
  · have H := hc.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h (hd x)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at H
    linarith


lemma optimal {u T : ℝ → ℝ} (h : Density μ f a b m M) (k : Density ν g c d n N)
    (ht : IsTransportMap μ ν T) (hc : ConvexOn ℝ univ u)
    (hd : ∀ x, HasDerivAt u (T x) x) :
    let cost : ℝ × ℝ → EReal := fun z => ↑(‖z.1 - z.2‖ ^ 2 / 2 : ℝ)
    IsOptimalMap cost μ ν T ∧
    ∀ S, IsOptimalMap cost μ ν S → S =ᵐ[(μ : Measure ℝ)] T := by
  intro cost
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let φ : ℝ → EReal := fun x => ↑(u x)
  have hp : ProperConvex φ := by
    refine ⟨fun x => by simp [φ], ⟨0, by simp [finiteDomain, φ]⟩, ?_⟩
    simpa [epigraph, φ, EReal.coe_le_coe_iff] using hc.convex_epigraph
  have he : ∀ᵐ z ∂(graphLaw μ T ht.1 : Measure (ℝ × ℝ)), z.2 = T z.1 := by
    rw [graphLaw, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk ht.1).aemeasurable
      (measurableSet_eq_fun measurable_snd (ht.1.comp measurable_fst))).mpr
      (Eventually.of_forall fun _ => rfl)
  have plan := RealLine.optimal_of_contact h.second k.second (graphLaw_mem_couplings ht)
    hp (continuous_coe_real_ereal.comp hu).lowerSemicontinuous
    (he.mono fun z hz => hz.symm ▸ contact hc hd z.1)
  obtain ⟨_,hm,S,_,_,uniq,_⟩ := RealLine.brenier h.moment k.moment h.ac
  have hcost : IsCost cost := by
    refine ⟨?_, 0, fun z => EReal.coe_le_coe_iff.mpr (by positivity)⟩
    exact (continuous_coe_real_ereal.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).div_const 2)).measurable
  have opt : IsOptimalMap cost μ ν T :=
    ⟨ht, (planCost_graphLaw hcost μ ht.1).symm.trans (plan.2.trans hm.symm)⟩
  exact ⟨opt, fun R hr => (uniq R hr).trans (uniq T opt).symm⟩

theorem transport : Spec.transport := by
  intro μ ν f g a b c d m M n N h k
  have F := h.regular
  have G := k.regular
  have ex : ∀ x, ∃ y ∈ Icc c d, cumulative ν y = cumulative μ x :=
    fun x => G.2.2.1.surjOn (unitCDF μ x)
  choose T eq using ex
  have tm : Monotone T := by
    intro x y hxy
    apply (G.2.1.le_iff_le (eq x).1 (eq y).1).mp
    rw [(eq x).2, (eq y).2]
    exact monoCDF μ hxy
  have ts : StrictMonoOn T (Icc a b) := by
    intro x hx y hy hxy
    apply (G.2.1.lt_iff_lt (eq x).1 (eq y).1).mp
    rw [(eq x).2, (eq y).2]
    exact F.2.1 hx hy hxy
  have sur : SurjOn T (Icc a b) (Icc c d) := by
    intro y hy
    obtain ⟨x,hx,he⟩ := F.2.2.1.surjOn (unitCDF ν y)
    exact ⟨x,hx,G.2.1.injOn (eq x).1 hy ((eq x).2.trans he)⟩
  have upper : ∀ x y, x ≤ y → T y - T x ≤ M / n * (y-x) := by
    intro x y hxy
    have H := (k.localBounds (eq x).1 (eq y).1 (tm hxy)).1
    rw [(eq x).2, (eq y).2] at H
    rw [div_mul_eq_mul_div, le_div_iff₀ k.2.1, mul_comm (T y - T x)]
    exact H.trans (h.upper x y hxy)
  have ht := continuous_of_upper (div_nonneg h.upperPos.le k.2.1.le) tm upper
  let u := fun x => ∫ t in (0 : ℝ)..x, T t
  have hd : ∀ x, HasDerivAt u (T x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (ht.intervalIntegrable _ _)
      ht.aestronglyMeasurable.stronglyMeasurableAtFilter ht.continuousAt
  have hc : ConvexOn ℝ univ u := by
    apply Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt)
    rwa [show deriv u = T from funext fun x => (hd x).deriv]
  refine ⟨F,G,T,u,eq,⟨fun x _ => (eq x).1,ts.injOn,sur⟩,ts,?_,?_,?_,ht,tm,hc,hd,
    optimal h k (push h k ht ts sur eq) hc hd⟩
  · intro x hx
    apply G.2.1.injOn (eq x).1 (left_mem_Icc.mpr k.1.le)
    rw [(eq x).2, k.ends.1]
    exact le_antisymm ((monoCDF μ hx).trans h.ends.1.le) (unitCDF μ x).1
  · intro x hx
    apply G.2.1.injOn (eq x).1 (right_mem_Icc.mpr k.1.le)
    rw [(eq x).2, k.ends.2]
    exact le_antisymm (unitCDF μ x).2 (h.ends.2.ge.trans (monoCDF μ hx))
  · intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm (T y)]
      exact this y hy x hx (le_of_not_ge hxy)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr (tm hxy))]
    refine ⟨?_, upper x y hxy⟩
    have H := (k.localBounds (eq x).1 (eq y).1 (tm hxy)).2
    rw [(eq x).2, (eq y).2] at H
    rw [div_mul_eq_mul_div, div_le_iff₀ k.upperPos, mul_comm (T y - T x)]
    exact (h.localBounds hx hy hxy).1.trans H

end A056.OT.IntervalMap
