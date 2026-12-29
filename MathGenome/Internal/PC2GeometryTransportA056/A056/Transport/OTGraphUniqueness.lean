import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGraphUniqueness
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_02

open MeasureTheory
open scoped ENNReal
namespace A056.OT

theorem ae_eq_of_graphLaw_eq : Spec.ae_eq_of_graphLaw_eq := by
  intro X Y _ _ _ μ T S hT hS he
  have hg : ∀ᵐ z ∂(graphLaw μ T hT : Measure (X × Y)), z.2 = S z.1 := by
    rw [he, graphLaw, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk hS).aemeasurable
      (measurableSet_eq_fun measurable_snd (hS.comp measurable_fst))).2
        (Filter.Eventually.of_forall fun _ => rfl)
  rw [graphLaw, ProbabilityMeasure.toMeasure_map] at hg
  exact ae_of_ae_map (measurable_id.prodMk hT).aemeasurable hg

private theorem average_cost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal} (hc : IsCost c) {π ρ σ : ProbabilityMeasure (X × Y)}
    (he : planCost c π = planCost c ρ) {a : ℝ≥0∞} (ha : a + a = 1)
    (hs : (σ : Measure (X × Y)) = a • (π : Measure (X × Y)) + a • (ρ : Measure (X × Y))) :
    planCost c σ = planCost c π := by
  obtain ⟨b, hb⟩ := hc.2
  let f := fun z => (c z - (b : EReal)).toENNReal
  have shift (p : ProbabilityMeasure (X × Y)) :
      planCost c p = ((∫⁻ z, f z ∂(p : Measure (X × Y))) : EReal) + b := by
    simpa [planCost, f, Measure.real] using
      (integral_shift (μ := (p : Measure (X × Y))) hc.1 hb).2
  rw [shift π, shift ρ] at he
  have eq := congrArg (fun x : EReal => x - (b : EReal)) he
  simp only [EReal.add_sub_cancel_right, EReal.coe_ennreal_eq_coe_ennreal_iff] at eq
  rw [shift σ, shift π, hs, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, ← eq, ← add_smul, ha, one_smul]

theorem optimal_graph_uniqueness : Spec.optimal_graph_uniqueness := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c hc _ hex hall
  obtain ⟨π, hp⟩ := hex
  have uniq : ∀ ρ, IsOptimalPlan c μ ν ρ → ρ = π := by
    intro ρ hr
    let a : ℝ≥0∞ := 2⁻¹
    have ha : a + a = 1 := by
      rw [← two_mul]
      exact ENNReal.mul_inv_cancel (by simp) (by simp)
    have hn : a ≠ 0 := by simp [a]
    obtain ⟨σ, hs, he⟩ := couplings_convex hp.1 hr.1 a a ha
    have ho : IsOptimalPlan c μ ν σ :=
      ⟨hs, (average_cost hc (hp.2.trans hr.2.symm) ha he).trans hp.2⟩
    obtain ⟨T, hT, ht⟩ := hall σ ho
    have hm : MeasurableSet {z : X × Y | z.2 = T z.1} :=
      measurableSet_eq_fun measurable_snd (hT.comp measurable_fst)
    have h : ∀ᵐ z ∂(σ : Measure (X × Y)), z.2 = T z.1 :=
      (prob_compl_eq_zero_iff hm).mpr ht
    rw [he, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hn,
      Measure.ae_ennreal_smul_measure_iff hn] at h
    exact (eq_graphLaw_of_full_mass hT hr.1 ((prob_compl_eq_zero_iff hm).mp h.2)).1.trans
      (eq_graphLaw_of_full_mass hT hp.1 ((prob_compl_eq_zero_iff hm).mp h.1)).1.symm
  obtain ⟨T, hT, ht⟩ := hall π hp
  obtain ⟨he, ht'⟩ := eq_graphLaw_of_full_mass hT hp.1 ht
  have hcost : mapCost c μ T = kantorovich c μ ν := by
    rw [← planCost_graphLaw hc μ hT, ← he, hp.2]
  have hmk : monge c μ ν = kantorovich c μ ν :=
    le_antisymm ((iInf₂_le T ht').trans hcost.le) (kantorovich_le_monge hc μ ν)
  refine ⟨⟨π, hp, uniq⟩, hmk, T, ⟨ht', hcost.trans hmk.symm⟩, he ▸ hp, ?_⟩
  intro S hS
  apply ae_eq_of_graphLaw_eq hS.1.1 hT
  exact (uniq _ ⟨graphLaw_mem_couplings hS.1,
    (planCost_graphLaw hc μ hS.1.1).trans (hS.2.trans hmk)⟩).trans he

end A056.OT
