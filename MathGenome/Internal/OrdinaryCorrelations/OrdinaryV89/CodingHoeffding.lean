import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingHoeffding

open MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory NNReal

namespace OrdinaryV89.CodingHoeffding

open Specs

private theorem oneSided {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → ℝ} (hind : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ) (hcenter : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hbounded : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ R) :
    μ.real {ω | δ ≤ Specs.average Y ω} ≤ Real.exp (-(m : ℝ) * δ ^ 2 / (2 * R ^ 2)) := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsub : ∀ i, HasSubgaussianMGF (Y i) (r ^ 2) μ := by
    intro i
    have hIcc : ∀ᵐ ω ∂μ, Y i ω ∈ Icc (-R) R :=
      (hbounded i).mono fun _ h => abs_le.mp h
    have hr : ‖R - -R‖₊ / 2 = r := by
      apply NNReal.eq
      change ‖R - -R‖ / 2 = R
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      ring
    simpa only [hr] using
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas i) hIcc (hcenter i)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := Finset.univ)
    (c := fun _ => r ^ 2) (fun i _ => hsub i) (ε := (m : ℝ) * δ)
    (mul_nonneg hm'.le hδ.le)
  have hset : {ω | δ ≤ Specs.average Y ω} = {ω | (m : ℝ) * δ ≤ ∑ i, Y i ω} := by
    ext ω
    simp [Specs.average, le_div_iff₀ hm', mul_comm δ]
  rw [hset]
  refine h.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast]
  have hr : (↑(r ^ 2) : ℝ) = R ^ 2 := NNReal.coe_pow r 2
  rw [hr]
  field_simp [hm'.ne', hR.ne']

/-- The two-sided deviation estimate for a single fixed message. -/
theorem fixedMessageTail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → ℝ} (hind : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ) (hcenter : ∀ i, ∫ ω, Y i ω ∂μ = 0)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hbounded : ∀ i, ∀ᵐ ω ∂μ, |Y i ω| ≤ R) :
    μ.real {ω | δ < |Specs.average Y ω|} ≤ 2 * Real.exp (-(m : ℝ) * δ ^ 2 / (2 * R ^ 2)) := by
  let Yneg : Fin m → Ω → ℝ := fun i ω => -Y i ω
  have hneg : iIndepFun Yneg μ := hind.comp (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)
  have hnegAvg (ω : Ω) : Specs.average Yneg ω = -Specs.average Y ω := by
    simp [Specs.average, Yneg, Finset.sum_neg_distrib, neg_div]
  have hplus := oneSided hm hind hmeas hcenter hR hδ hbounded
  have hminus := oneSided hm hneg (fun i => (hmeas i).neg)
    (fun i => by simp [Yneg, integral_neg, hcenter i]) hR hδ
    (fun i => by simpa [Yneg] using hbounded i)
  calc
    μ.real {ω | δ < |Specs.average Y ω|}
      ≤ μ.real ({ω | δ ≤ Specs.average Y ω} ∪ {ω | δ ≤ Specs.average Yneg ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        change δ < |Specs.average Y ω| at hω
        rcases lt_abs.mp hω with h | h
        · exact Or.inl h.le
        · exact Or.inr (by rw [mem_ofPred_eq, hnegAvg]; exact h.le)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

private theorem averageAbsLe {Ω : Type*} {m : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → ℝ} {ω : Ω} {R : ℝ} (h : ∀ i, |Y i ω| ≤ R) :
    |Specs.average Y ω| ≤ R := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [Specs.average, abs_div, abs_of_pos hm', div_le_iff₀ hm']
  calc
    |∑ i, Y i ω| ≤ ∑ i, |Y i ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, R := Finset.sum_le_sum (fun i _ => h i)
    _ = R * (m : ℝ) := by simp [mul_comm]

private theorem measurableSelect {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {f : Fin K → Ω → ℝ} (hf : ∀ j, Measurable (f j))
    {J : Ω → Fin K} (hJ : Measurable J) :
    Measurable (fun ω => f (J ω) ω) := by
  intro s hs
  have heq : (fun ω => f (J ω) ω) ⁻¹' s =
      ⋃ j, (J ⁻¹' {j}) ∩ (f j ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨J ω, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun j => (hJ (measurableSet_singleton j)).inter (hf j hs)

private theorem aemeasurableAverage {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {Y : Fin m → Ω → ℝ} (h : ∀ i, AEMeasurable (Y i) μ) :
    AEMeasurable (Specs.average Y) μ := by
  unfold Specs.average
  fun_prop

theorem messageBounds : Specs.MessageBounds := by
  intro Ω _ μ _ m K hm _ X R δ hR hδ hX
  have hExceptional : exceptional X δ = ⋃ j, {ω | δ < |Specs.average (X j) ω|} := by
    ext ω
    simp [exceptional]
  have htail : μ.real (exceptional X δ) ≤ tailBound m K R δ := by
    rw [hExceptional]
    calc
      _ ≤ ∑ j : Fin K, μ.real {ω | δ < |Specs.average (X j) ω|} :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin K, 2 * Real.exp (-(m : ℝ) * δ ^ 2 / (2 * R ^ 2)) :=
        Finset.sum_le_sum fun j _ =>
          fixedMessageTail hm (hX j).1 (hX j).2.1 (hX j).2.2.1 hR hδ (hX j).2.2.2
      _ = _ := by simp [tailBound, mul_assoc, mul_comm]
  refine ⟨htail, ?_⟩
  intro J hJ
  have ha (j : Fin K) : AEMeasurable (fun ω => |Specs.average (X j) ω|) μ :=
    by simpa [Real.norm_eq_abs] using (aemeasurableAverage (hX j).2.1).norm
  have hbound : ∀ᵐ ω ∂μ, ∀ j i, |X j i ω| ≤ R := by
    simpa only [ae_all_iff] using fun j i => (hX j).2.2.2 i
  have hE : NullMeasurableSet (exceptional X δ) μ := by
    rw [hExceptional]
    exact NullMeasurableSet.iUnion fun j => nullMeasurableSet_lt aemeasurable_const (ha j)
  classical
  let f : Ω → ℝ := fun ω => |Specs.average (X (J ω)) ω|
  let d : Ω → ℝ := (exceptional X δ).indicator (fun _ => R)
  have hf : AEMeasurable f μ := by
    refine (measurableSelect (fun j => (ha j).measurable_mk) hJ.measurable_mk).aemeasurable.congr ?_
    have hAll : ∀ᵐ ω ∂μ, ∀ j, |Specs.average (X j) ω| = (ha j).mk _ ω :=
      ae_all_iff.mpr fun j => (ha j).ae_eq_mk
    filter_upwards [hAll, hJ.ae_eq_mk] with ω hω hJω
    change _ = |Specs.average (X (J ω)) ω|
    rw [← hJω]
    exact (hω (J ω)).symm
  have hfbound : ∀ᵐ ω ∂μ, f ω ≤ R :=
    hbound.mono fun ω hω => averageAbsLe hm (hω (J ω))
  have hfi : Integrable f μ :=
    (integrable_const R).mono' hf.aestronglyMeasurable
      (hfbound.mono fun ω hω => by simpa [f, Real.norm_eq_abs] using hω)
  have hdi : Integrable d μ := Integrable.indicator₀ (integrable_const R) hE
  calc
    ∫ ω, f ω ∂μ ≤ ∫ ω, (δ + d ω) ∂μ := by
      apply integral_mono_ae hfi ((integrable_const δ).add hdi)
      filter_upwards [hfbound] with ω hω
      change f ω ≤ δ + d ω
      by_cases he : ω ∈ exceptional X δ
      · have hd : d ω = R := indicator_of_mem he _
        linarith
      · have hle : f ω ≤ δ := le_of_not_gt (fun hh => he ⟨J ω, hh⟩)
        simpa [d, indicator_of_notMem he] using hle
    _ = δ + R * μ.real (exceptional X δ) := by
      rw [integral_add (integrable_const δ) hdi]
      simp [d, integral_indicator₀ hE, integral_const, mul_comm]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left htail hR.le) δ

theorem conditionalMessageBounds : Specs.ConditionalMessageBounds := by
  intro B Ω _ _ ν _ κ _ m K hm hK X R δ hR hδ hX hfamily
  refine ⟨?_, ?_⟩
  · filter_upwards [hfamily] with b hb
    exact (messageBounds (κ b) hm hK (X b) R δ hR hδ hb).1
  intro J hJ
  have hcond : ∀ᵐ b ∂ν, (∫ ω, |Specs.average (X b (J (b, ω))) ω| ∂κ b) ≤
      δ + R * tailBound m K R δ := by
    filter_upwards [hfamily] with b hb
    exact (messageBounds (κ b) hm hK (X b) R δ hR hδ hb).2 _
      (hJ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  refine ⟨hcond, ?_⟩
  let f : B × Ω → ℝ := fun p => |Specs.average (X p.1 (J p)) p.2|
  have hf : Measurable f := by
    refine measurableSelect (f := fun j (p : B × Ω) => |Specs.average (X p.1 j) p.2|) ?_ hJ
    intro j
    unfold Specs.average
    fun_prop
  have hfbound : ∀ᵐ p ∂(ν ⊗ₘ κ), f p ≤ R := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_le hf measurable_const)
    filter_upwards [hfamily] with b hb
    have hAll : ∀ᵐ ω ∂κ b, ∀ j i, |X b j i ω| ≤ R := by
      simpa only [ae_all_iff] using fun j i => (hb j).2.2.2 i
    filter_upwards [hAll] with ω hω
    exact averageAbsLe hm (hω (J (b, ω)))
  have hfi : Integrable f (ν ⊗ₘ κ) :=
    (integrable_const R).mono' hf.aestronglyMeasurable
      (hfbound.mono fun p hp => by simpa [f, Real.norm_eq_abs] using hp)
  change (∫ p, f p ∂(ν ⊗ₘ κ)) ≤ _
  rw [Measure.integral_compProd hfi]
  calc
    _ ≤ ∫ _ : B, (δ + R * tailBound m K R δ) ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun b =>
        integral_nonneg (fun ω => abs_nonneg _)) (integrable_const _) hcond
    _ = _ := by simp

end OrdinaryV89.CodingHoeffding
