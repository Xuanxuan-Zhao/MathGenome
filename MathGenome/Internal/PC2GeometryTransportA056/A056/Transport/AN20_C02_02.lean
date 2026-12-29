import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C02_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCellMatching
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTContinuityCells
import Mathlib.MeasureTheory.Measure.RegularityCompacts

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace A056.OT

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace.SeparableSpace X]

private def displacement (π : ProbabilityMeasure (X × X)) : ℝ :=
  ∫ z, min 1 (dist z.1 z.2) ∂(π : Measure (X × X))

private lemma tailBound (π : ProbabilityMeasure (X × X)) {δ : ℝ} (hδ : 0 < δ) :
    displacement π ≤ δ + (π : Measure (X × X)).real {z | δ < dist z.1 z.2} := by
  let E : Set (X × X) := {z | δ < dist z.1 z.2}
  have he : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  let ρ := (π : Measure (X × X))
  have hf : Integrable (fun z : X × X => min 1 (dist z.1 z.2)) ρ := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · exact (measurable_const.min (measurable_fst.dist measurable_snd)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)]
      exact min_le_left _ _
  have hi : Integrable (E.indicator (1 : X × X → ℝ)) ρ :=
    (integrable_const (1 : ℝ)).indicator he
  have hc : Integrable (fun _ : X × X => δ) ρ := integrable_const _
  calc
    _ ≤ ∫ z, δ + E.indicator (1 : X × X → ℝ) z ∂ρ := by
      apply integral_mono hf (hc.add hi)
      intro z
      change min 1 (dist z.1 z.2) ≤ δ + E.indicator (1 : X × X → ℝ) z
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz, Pi.one_apply]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left hδ.le)
      · rw [indicator_of_notMem hz, add_zero]
        exact (min_le_right _ _).trans (le_of_not_gt hz)
    _ = _ := by rw [integral_add hc hi, integral_indicator_one he, integral_const]; simp [ρ, E]

private lemma smallPlans [CompleteSpace X] {ν : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto ν atTop (𝓝 μ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ π ∈ couplings (ν j) μ, displacement π < ε := by
  let δ := ε / 2
  have hd : 0 < δ := half_pos hε
  let v := (μ : Measure X)
  let u := fun j => (ν j : Measure X)
  obtain ⟨K, _, hK, hsmall⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (measure_ne_top v univ) (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨n, A, hcov, hdis, ha⟩ := A056.Transport.continuityCells μ hK hd
  have hm (i) := (ha i).1
  let m := fun j i => min (u j (A i)) (v (A i))
  have hsum : Tendsto (fun j => ∑ i, m j i) atTop (𝓝 (v (⋃ i, A i))) := by
    rw [measure_iUnion hdis hm, tsum_fintype]
    apply tendsto_finsetSum
    intro i _
    have ht : Tendsto (fun j => u j (A i)) atTop (𝓝 (v (A i))) := by
      simpa only [u, v, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ENNReal.tendsto_coe] using (ha i).2.2.2 ν h
    simpa only [min_self] using ht.min (tendsto_const_nhds (x := v (A i)))
  have hr : Tendsto (fun j => 1 - ∑ i, m j i) atTop (𝓝 (v (⋃ i, A i)ᶜ)) := by
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion hm)]
    exact ENNReal.Tendsto.sub tendsto_const_nhds hsum (Or.inl ENNReal.one_ne_top)
  have hl : v (⋃ i, A i)ᶜ < ENNReal.ofReal δ := by
    simp only [sdiff_eq, univ_inter] at hsmall
    exact lt_of_le_of_lt (measure_mono (compl_subset_compl.mpr hcov)) hsmall
  filter_upwards [hr.eventually (gt_mem_nhds hl)] with j hj
  obtain ⟨π, C, R, hp, heq, hc, hR, _⟩ := cellMatching (ν j) μ A hm hdis
  refine ⟨π, hp, (tailBound π hd).trans_lt ?_⟩
  let E : Set (X × X) := {z | δ < dist z.1 z.2}
  have hzero (i) : C i E = 0 := by
    refine measure_mono_null ?_ (hc i).2.2.1
    intro z hz hzA
    exact (not_lt_of_ge ((ha i).2.1 z.1 hzA.1 z.2 hzA.2)) hz
  have hb : (π : Measure (X × X)) E < ENNReal.ofReal δ := by
    rw [heq, Measure.add_apply, Measure.sum_apply_of_countable, tsum_fintype]
    simp only [hzero, Finset.sum_const_zero, add_zero]
    exact (measure_mono (subset_univ E)).trans_lt (hR ▸ hj : R univ < ENNReal.ofReal δ)
  exact (add_lt_add_right (ENNReal.toReal_lt_of_lt_ofReal hb) δ).trans_eq (add_halves ε)

omit [BorelSpace X] [TopologicalSpace.SeparableSpace X] in
private lemma displacement_nonneg (π : ProbabilityMeasure (X × X)) :
    0 ≤ displacement π :=
  integral_nonneg fun _ => le_min zero_le_one dist_nonneg

theorem weakPairing {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto ν atTop (𝓝 μ)) :
    ∃ β : ℕ → ProbabilityMeasure (X × X),
      (∀ j, β j ∈ couplings (ν j) μ) ∧
      Tendsto (fun j => ∫ z, min 1 (dist z.1 z.2) ∂(β j : Measure (X × X))) atTop (𝓝 0) := by
  let S := fun j => displacement '' couplings (ν j) μ
  have hn (j) : (S j).Nonempty := by
    obtain ⟨π, _, _, hp, _⟩ := cellMatching (ν j) μ (fun _ : Fin 0 => ∅)
      (fun _ => MeasurableSet.empty) (fun i => Fin.elim0 i)
    exact ⟨_, π, hp, rfl⟩
  have hb (j) : BddBelow (S j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, _, rfl⟩
    exact displacement_nonneg π
  have approx (j : ℕ) : ∃ π ∈ couplings (ν j) μ,
      displacement π < sInf (S j) + 1 / ((j : ℝ) + 1) := by
    obtain ⟨_, ⟨π, hp, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (hn j)
      (lt_add_of_pos_right (sInf (S j)) (show 0 < 1 / ((j : ℝ) + 1) by positivity))
    exact ⟨π, hp, ht⟩
  choose β hβ hnear using approx
  refine ⟨β, hβ, tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun j => ha.trans_le (displacement_nonneg (β j))), ?_⟩⟩
  intro ε hε
  have ht : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [smallPlans h (half_pos hε), ht.eventually (gt_mem_nhds (half_pos hε))]
    with j hj hsmall
  obtain ⟨π, hp, hπ⟩ := hj
  have hi := csInf_le (hb j) (show displacement π ∈ S j from ⟨π, hp, rfl⟩)
  exact (hnear j).trans ((add_lt_add (hi.trans_lt hπ) hsmall).trans_eq (add_halves ε))

end A056.OT
