import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantileLaw
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuantile
import Mathlib.Probability.CDF

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace A056.Transport
open QuantileLawSpec
attribute [local instance] uniform01_probability

private theorem cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    cdf μ = ⇑(ProbabilityTheory.cdf μ) :=
  funext fun x => (ProbabilityTheory.cdf_eq_real μ x).symm

theorem quantile_le_iff : QuantileLawSpec.quantile_le_iff := by
  intro μ _ u hu x
  unfold quantile
  rw [cdf_eq]
  have hn : {y | u ≤ ProbabilityTheory.cdf μ y}.Nonempty := by
    obtain ⟨y, hy⟩ := ((ProbabilityTheory.tendsto_cdf_atTop μ).eventually
      (lt_mem_nhds hu.2)).exists
    exact ⟨y, le_of_lt hy⟩
  constructor
  · intro h
    apply ge_of_tendsto ((ProbabilityTheory.cdf μ).right_continuous x |>.mono
      Ioi_subset_Ici_self |>.tendsto)
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hn (h.trans_lt hy)
    exact le_trans hz (ProbabilityTheory.monotone_cdf μ hzy.le)
  · intro h
    refine csInf_le ?_ h
    obtain ⟨y, hy⟩ := ((ProbabilityTheory.tendsto_cdf_atBot μ).eventually
      (gt_mem_nhds hu.1)).exists
    exact ⟨y, fun z hz => le_of_not_gt fun hzy =>
      (not_le_of_gt hy) (le_trans hz (ProbabilityTheory.monotone_cdf μ hzy.le))⟩

theorem quantile_monotoneOn : QuantileLawSpec.quantile_monotoneOn := by
  intro μ _ u hu v hv huv
  exact (quantile_le_iff μ hu _).2 (huv.trans ((quantile_le_iff μ hv _).1 le_rfl))

theorem quantile_leftContinuous : QuantileLawSpec.quantile_leftContinuous := by
  intro μ _ u hu
  have he : ∀ᶠ v in 𝓝[≤] u, v ∈ Ioo (0 : ℝ) 1 :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu)
  apply tendsto_order.2
  constructor
  · intro x hx
    have hl := lt_of_not_ge (mt (quantile_le_iff μ hu x).2 (not_le.mpr hx))
    filter_upwards [he, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)] with v hv h
    exact lt_of_not_ge (mt (quantile_le_iff μ hv x).1 (not_le.mpr h))
  · intro x hx
    filter_upwards [he, self_mem_nhdsWithin] with v hv h
    exact (quantile_monotoneOn μ hv hu h).trans_lt hx

theorem measurable_quantile : QuantileLawSpec.measurable_quantile := by
  intro μ _
  apply measurable_of_Iic
  intro x
  have he : quantile μ ⁻¹' Iic x =
      (Ioo 0 1 ∩ Iic (cdf μ x)) ∪
      ((Ioo (0 : ℝ) 1)ᶜ ∩ (fun u : ℝ => if u = 1 then quantile μ 1 else 0) ⁻¹' Iic x) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, quantile_le_iff μ hu]
    by_cases h : u = 1
    · subst u
      simp
    have hq : quantile μ u = 0 := by
      unfold quantile
      rw [cdf_eq]
      by_cases h0 : 0 < u
      · have h1 : 1 < u := lt_of_le_of_ne (not_lt.mp (fun h1 => hu ⟨h0,h1⟩)) (Ne.symm h)
        rw [show {y | u ≤ ProbabilityTheory.cdf μ y} = ∅ from
          eq_empty_of_forall_notMem fun y => not_le.mpr
            ((ProbabilityTheory.cdf_le_one μ y).trans_lt h1), Real.sInf_empty]
      · apply Real.sInf_of_not_bddBelow
        rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := exists_lt a
        exact hb.not_ge (ha (show u ≤ ProbabilityTheory.cdf μ b from
          (not_lt.mp h0).trans (ProbabilityTheory.cdf_nonneg μ b)))
    simp [hu, h, hq]
  rw [he]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter
    ((Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const)
      measurableSet_Iic))

private theorem uniform_event {s : Set ℝ} (hs : MeasurableSet s) {a : ℝ} (ha : a ≤ 1)
    (h : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ s ↔ u ≤ a) :
    uniform01 s = ENNReal.ofReal a := by
  rw [uniform01, Measure.restrict_apply hs,
    show s ∩ Ioo (0 : ℝ) 1 = Iic a ∩ Ioo 0 1 from
      Set.ext fun u => and_congr_left (h u),
    measure_congr (show Iic a ∩ Ioo 0 1 =ᵐ[volume] Iic a ∩ Ioc 0 1 from
      EventuallyEqSet.inter (by rfl) Ioo_ae_eq_Ioc),
    Iic_inter_Ioc_of_le ha, Real.volume_Ioc, sub_zero]

theorem map_quantile : QuantileLawSpec.map_quantile := by
  intro μ _
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_quantile μ) measurableSet_Iic,
    ← ProbabilityTheory.ofReal_cdf μ x]
  apply uniform_event ((measurable_quantile μ) measurableSet_Iic) (ProbabilityTheory.cdf_le_one μ x)
  rw [← cdf_eq]
  exact fun u hu => quantile_le_iff μ hu x

theorem quantile_marginals : QuantileLawSpec.quantile_marginals := by
  intro μ ν _ _
  have hm := (measurable_quantile μ).prodMk (measurable_quantile ν)
  dsimp only
  rw [Measure.map_map measurable_fst hm, Measure.map_map measurable_snd hm]
  exact ⟨map_quantile μ, map_quantile ν⟩

theorem quantile_joint_cdf : QuantileLawSpec.quantile_joint_cdf := by
  intro μ ν _ _ x y
  have hm := (measurable_quantile μ).prodMk (measurable_quantile ν)
  have hs : MeasurableSet (Iic x ×ˢ Iic y) := measurableSet_Iic.prod measurableSet_Iic
  rw [Measure.map_apply hm hs]
  refine uniform_event (hm hs) (min_le_of_left_le ?_) ?_
  · rw [cdf_eq]
    exact ProbabilityTheory.cdf_le_one μ x
  · intro u hu
    change quantile μ u ≤ x ∧ quantile ν u ≤ y ↔ _
    rw [quantile_le_iff μ hu, quantile_le_iff ν hu, le_min_iff]

private theorem extend_ray {π ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (s : Set (ℝ × ℝ))
    (h : ∀ x, π (f ⁻¹' Iic x ∩ s) = ρ (f ⁻¹' Iic x ∩ s))
    {t : Set ℝ} (ht : MeasurableSet t) :
    π (f ⁻¹' t ∩ s) = ρ (f ⁻¹' t ∩ s) := by
  have he : (π.restrict s).map f = (ρ.restrict s).map f := by
    apply Measure.ext_of_Iic
    intro x
    simp only [Measure.map_apply hf measurableSet_Iic,
      Measure.restrict_apply (hf measurableSet_Iic), h x]
  rw [← Measure.restrict_apply (hf ht), ← Measure.restrict_apply (μ := ρ) (hf ht),
    ← Measure.map_apply hf ht, ← Measure.map_apply hf ht, he]

theorem eq_quantile_joint : QuantileLawSpec.eq_quantile_joint := by
  intro μ ν _ _ π _ h
  apply Measure.ext_prod
  intro s t hs ht
  rw [show s ×ˢ t = Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t from rfl]
  refine extend_ray Prod.fst measurable_fst _ ?_ hs
  intro x
  rw [inter_comm]
  refine extend_ray Prod.snd measurable_snd _ ?_ ht
  intro y
  rw [inter_comm]
  exact (h x y).trans (quantile_joint_cdf μ ν x y).symm

theorem cdf_quantile : QuantileLawSpec.cdf_quantile := by
  intro μ _ _ u hu
  refine le_antisymm ?_ ((quantile_le_iff μ hu _).1 le_rfl)
  let q := quantile μ u
  have hz := (ProbabilityTheory.cdf μ).measure_singleton q
  rw [ProbabilityTheory.measure_cdf, measure_singleton, eq_comm,
    ENNReal.ofReal_eq_zero, sub_nonpos] at hz
  rw [cdf_eq]
  refine hz.trans (le_of_tendsto ((ProbabilityTheory.monotone_cdf μ).tendsto_leftLim q) ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← cdf_eq]
  exact le_of_not_gt fun h => (not_le.mpr hx) ((quantile_le_iff μ hu x).2 h.le)

theorem measurable_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (cdf μ) := by
  rw [cdf_eq]
  exact (ProbabilityTheory.monotone_cdf μ).measurable

private theorem cdf_interior (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0 : ℝ) 1 := by
  have he : ∀ᵐ x ∂uniform01.map (quantile μ), cdf μ x ∈ Ioo (0 : ℝ) 1 := by
    apply (ae_map_iff (measurable_quantile μ).aemeasurable
      (p := fun x => cdf μ x ∈ Ioo (0 : ℝ) 1) (measurable_cdf μ measurableSet_Ioo)).2
    filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo] with u hu
    rw [cdf_quantile μ hu]
    exact hu
  rwa [map_quantile μ] at he

theorem cdf_endpoints_null : QuantileLawSpec.cdf_endpoints_null := by
  intro μ _ _
  apply measure_mono_null (t := {x | ¬ cdf μ x ∈ Ioo (0 : ℝ) 1}) _ (ae_iff.mp (cdf_interior μ))
  intro x hx hx'
  exact Or.elim hx (ne_of_gt hx'.1) (ne_of_lt hx'.2)

theorem measurable_quantile_extension : QuantileLawSpec.measurable_quantile_extension := by
  intro μ ν _ _ g hg
  exact Measurable.ite (measurable_cdf μ measurableSet_Ioo)
    ((measurable_quantile ν).comp (measurable_cdf μ)) hg

theorem quantile_graph : QuantileLawSpec.quantile_graph := by
  intro μ ν _ _ _ T hT
  let S := quantile ν ∘ cdf μ
  have hs : Measurable S := (measurable_quantile ν).comp (measurable_cdf μ)
  have he : T =ᵐ[μ] S := (cdf_interior μ).mono hT
  have hp : (fun x => (x, T x)) =ᵐ[μ] (fun x => (x, S x)) := by
    filter_upwards [he] with x hx
    rw [hx]
  have hq : S ∘ quantile μ =ᵐ[uniform01] quantile ν := by
    filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [S, Function.comp_apply, cdf_quantile μ hu]
  refine ⟨he, hs.aemeasurable.congr he.symm, ?_, ?_⟩
  · rw [Measure.map_congr he, ← map_quantile μ, Measure.map_map hs (measurable_quantile μ),
      Measure.map_congr hq, map_quantile ν]
  · rw [Measure.map_congr hp]
    have e := Measure.map_map (μ := uniform01) (measurable_id.prodMk hs) (measurable_quantile μ)
    rw [map_quantile μ] at e
    refine e.trans (Measure.map_congr ?_)
    filter_upwards [hq] with u hu
    exact Prod.ext rfl hu

end A056.Transport
