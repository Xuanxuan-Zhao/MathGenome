import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickIntensity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.ListTails
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

open private lengthSequence_norm_eq_tsum_abs from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.RankMeasurable

local notation "pdLaw" => (poissonDirichletOne : Measure LengthSequence)

private def retainedMass (δ : ℝ) (a : LengthSequence) : ℝ := ‖truncateLengths δ a‖
private def discardedMass (δ : ℝ) (a : LengthSequence) : ℝ := ‖a - truncateLengths δ a‖

private theorem measurable_retainedMass (δ : ℝ) : Measurable (retainedMass δ) :=
  (measurable_truncateLengths δ).norm

private theorem measurable_discardedMass (δ : ℝ) : Measurable (discardedMass δ) := by
  have h : Measurable (fun a => a - truncateLengths δ a) := by
    apply measurable_lengthSequence_of_eval
    intro i
    have hi : Measurable (fun a : LengthSequence => a i) :=
      (lp.lipschitzWith_one_eval 1 i).continuous.measurable
    simp only [lp.coeFn_sub, Pi.sub_apply]
    exact hi.sub (hi.comp (measurable_truncateLengths δ))
  exact h.norm

private theorem ae_nonneg_mass_one : ∀ᵐ a ∂pdLaw, (∀ i, 0 ≤ a i) ∧ (∑' i, a i) = 1 := by
  have heval (i : ℕ) : Measurable (fun a : LengthSequence => a i) :=
    (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hset : MeasurableSet {a : LengthSequence | ∀ i, 0 ≤ a i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (heval i)
  have hn : ∀ᵐ a ∂pdLaw, ∀ i, 0 ≤ a i := by
    have hm : Measurable (fun v => rankedLengths (stickLengths v)) :=
      measurable_rankedLengths.comp measurable_stickLengths
    change ∀ᵐ a ∂Measure.map (fun v => rankedLengths (stickLengths v)) (stickInputs : Measure _),
      a ∈ {a : LengthSequence | ∀ i, 0 ≤ a i}
    apply (ae_map_iff (μ := (stickInputs : Measure (ℕ → ℝ))) hm.aemeasurable hset).mpr
    filter_upwards [ae_stickInputs_mem_openUnitInterval] with v hv
    have hc i : v i ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hv i)
    exact rankedLengths_nonneg (stickLengths_memℓp hc) (stickLengths_nonneg hc)
  have hs : ∀ᵐ a ∂pdLaw, (∑' i, a i) = 1 := by
    have hms : MeasurableSet {a : LengthSequence | (∑' i, a i) = 1} :=
      measurableSet_eq_fun (Measurable.tsum heval) measurable_const
    exact (mem_ae_iff_prob_eq_one hms).mpr poissonDirichletOne_mass_one
  exact hn.and hs

private theorem ae_retained_add_discarded (δ : ℝ) :
    ∀ᵐ a ∂pdLaw, retainedMass δ a + discardedMass δ a = 1 := by
  filter_upwards [ae_nonneg_mass_one] with a ha
  have ht (i : ℕ) : 0 ≤ truncateLengths δ a i := by
    rw [truncateLengths_apply]
    split <;> simp [ha.1 i]
  have hd (i : ℕ) : 0 ≤ (a - truncateLengths δ a) i := by
    rw [lp.coeFn_sub, Pi.sub_apply, truncateLengths_apply]
    split <;> simp [ha.1 i]
  simp only [retainedMass, discardedMass, lengthSequence_norm_eq_tsum_abs,
    abs_of_nonneg (ht _), abs_of_nonneg (hd _)]
  rw [← (lp.memℓp (truncateLengths δ a)).summable_of_one.tsum_add
    (lp.memℓp (a - truncateLengths δ a)).summable_of_one]
  exact (tsum_congr fun i => by rw [lp.coeFn_sub, Pi.sub_apply]; abel).trans ha.2

private theorem lintegral_retainedMass_pointwise (δ : ℝ) (hδ : 0 < δ) (a : LengthSequence) :
    (∫⁻ x : Fin 1 → ℝ, ENNReal.ofReal (x 0) ∂lengthTupleMeasure δ 1 a) =
      ENNReal.ofReal (retainedMass δ a) := by
  classical
  have hf : Measurable (fun x : Fin 1 → ℝ => ENNReal.ofReal (x 0)) :=
    (measurable_pi_apply 0).ennreal_ofReal
  rw [retainedMass, lengthSequence_norm_eq_tsum_abs, ENNReal.ofReal_tsum_of_nonneg
    (fun _ => abs_nonneg _) (lp.memℓp (truncateLengths δ a)).summable_of_one.abs]
  simp only [ListsSpec.lengthTupleMeasure, lintegral_sum_measure]
  rw [← (Function.Embedding.oneEmbeddingEquiv (one := Fin 1) (α := ℕ)).tsum_eq]
  apply tsum_congr
  intro e
  simp only [Fin.forall_fin_one, Function.Embedding.oneEmbeddingEquiv, Equiv.coe_fn_mk,
    Fin.default_eq_zero]
  by_cases he : δ < a (e 0)
  · simp [he, lintegral_dirac' _ hf, truncateLengths_apply, abs_of_nonneg (hδ.trans he).le]
  · simp [he, truncateLengths_apply]

private theorem lintegral_simplexIntensity_one {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ x : Fin 1 → ℝ, ENNReal.ofReal (x 0) ∂simplexIntensity δ 1) =
      ENNReal.ofReal (1 - δ) := by
  classical
  let f : (Fin 1 → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (x 0)
  have hf : Measurable f := (measurable_pi_apply 0).ennreal_ofReal
  let A := {x : Fin 1 → ℝ | x 0 ∈ Ioo δ 1}
  have hA : MeasurableSet A := measurableSet_Ioo.preimage (measurable_pi_apply 0)
  change (∫⁻ x, f x ∂simplexIntensity δ 1) = _
  unfold simplexIntensity StickIntensitySpec.simplexIntensity
  rw [lintegral_withDensity_eq_lintegral_mul₀ _ hf.aemeasurable]
  · calc
      _ = ∫⁻ x : Fin 1 → ℝ, A.indicator 1 x := by
        apply lintegral_congr
        intro x
        simp only [Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one, Pi.mul_apply]
        by_cases hx : x 0 ∈ Ioo δ 1
        · simp [f, A, hx.1, hx.2, ENNReal.inv_mul_cancel
            (ENNReal.ofReal_pos.mpr (hδ.trans hx.1)).ne' ENNReal.ofReal_ne_top]
        · have h : ¬ (δ < x 0 ∧ x 0 < 1) := hx
          rw [ite_eq_right h, zero_mul, indicator_of_notMem (show x ∉ A from hx)]
      _ = volume A := lintegral_indicator_one hA
      _ = ENNReal.ofReal (1 - δ) := by
        have hvol := (volume_preserving_funUnique (Fin 1) ℝ).map_eq
        have heval : MeasurableEquiv.funUnique (Fin 1) ℝ = (fun x : Fin 1 → ℝ => x 0) := rfl
        have hm : Measure.map (fun x : Fin 1 → ℝ => x 0) volume = volume := heval ▸ hvol
        calc
          volume A = Measure.map (fun x : Fin 1 → ℝ => x 0) volume (Ioo δ 1) :=
            (Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioo).symm
          _ = ENNReal.ofReal (1 - δ) := by rw [hm, Real.volume_Ioo]
  · have hw : Measurable (fun x : Fin 1 → ℝ =>
        if x 0 ∈ Ioo δ 1 then (ENNReal.ofReal (x 0))⁻¹ else 0) :=
      (measurable_pi_apply 0).ennreal_ofReal.inv.ite hA measurable_const
    simpa only [Fin.forall_fin_one, Fin.sum_univ_one, Fin.prod_univ_one, mem_Ioo] using
      hw.aemeasurable (μ := (volume : Measure (Fin 1 → ℝ)))

private theorem lintegral_retainedMass {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    (∫⁻ a, ENNReal.ofReal (retainedMass δ a) ∂pdLaw) = ENNReal.ofReal (1 - δ) := by
  have hk : Measurable (lengthTupleMeasure δ 1) :=
    Measure.measurable_of_measurable_coe _ fun _ hA => measurable_lengthTupleMeasure_apply δ 1 hA
  have hbind : Measure.bind pdLaw (lengthTupleMeasure δ 1) = simplexIntensity δ 1 := by
    ext A hA
    rw [Measure.bind_apply hA hk.aemeasurable]
    exact poissonDirichletOne_factorialIntensity δ 1 hδ hδ₁ (by decide) A hA
  simp_rw [← lintegral_retainedMass_pointwise δ hδ]
  rw [← Measure.lintegral_bind hk.aemeasurable (measurable_pi_apply (0 : Fin 1)).ennreal_ofReal.aemeasurable,
    hbind]
  exact lintegral_simplexIntensity_one hδ

theorem poissonDirichletOne_meanDiscardedMass : ListTailsSpec.meanDiscardedMassStatement := by
  intro δ hδ hδ₁
  change Integrable (discardedMass δ) pdLaw ∧ (∫ a, discardedMass δ a ∂pdLaw) = δ
  have hr : Integrable (retainedMass δ) pdLaw :=
    (integrable_const (1 : ℝ)).mono' (measurable_retainedMass δ).aestronglyMeasurable <| by
      filter_upwards [ae_retained_add_discarded δ] with a ha
      rw [Real.norm_of_nonneg (show 0 ≤ retainedMass δ a from norm_nonneg _)]
      linarith only [ha, (show 0 ≤ discardedMass δ a from norm_nonneg _)]
  have hd : Integrable (discardedMass δ) pdLaw :=
    (integrable_const (1 : ℝ)).mono' (measurable_discardedMass δ).aestronglyMeasurable <| by
      filter_upwards [ae_retained_add_discarded δ] with a ha
      rw [Real.norm_of_nonneg (show 0 ≤ discardedMass δ a from norm_nonneg _)]
      linarith only [ha, (show 0 ≤ retainedMass δ a from norm_nonneg _)]
  have hret : (∫ a, retainedMass δ a ∂pdLaw) = 1 - δ := by
    have h := (ofReal_integral_eq_lintegral_ofReal hr (ae_of_all _ fun _ => norm_nonneg _)).trans
      (lintegral_retainedMass hδ hδ₁)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)
      (sub_nonneg.mpr hδ₁.le)).mp h
  have htotal : (∫ a, retainedMass δ a + discardedMass δ a ∂pdLaw) = 1 :=
    (integral_congr_ae (ae_retained_add_discarded δ)).trans (by simp)
  rw [integral_add hr hd, hret] at htotal
  exact ⟨hd, by linarith⟩

theorem poissonDirichletOne_discardedMass_bound : ListTailsSpec.discardedMassBoundStatement := by
  intro δ ε hδ hδ₁ hε
  change pdLaw {a | ε ≤ discardedMass δ a} ≤ ENNReal.ofReal (δ / ε)
  obtain ⟨hi, he⟩ := poissonDirichletOne_meanDiscardedMass δ hδ hδ₁
  change Integrable (discardedMass δ) pdLaw at hi
  change (∫ a, discardedMass δ a ∂pdLaw) = δ at he
  rw [ENNReal.ofReal_div_of_pos hε]
  have hint := (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _))
  rw [he] at hint
  rw [hint]
  have hmark := meas_ge_le_lintegral_div (μ := pdLaw)
    (measurable_discardedMass δ).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  have hset : {a | ENNReal.ofReal ε ≤ ENNReal.ofReal (discardedMass δ a)} =
      {a | ε ≤ discardedMass δ a} := by
    ext a
    exact ENNReal.ofReal_le_ofReal_iff (show 0 ≤ discardedMass δ a from norm_nonneg _)
  rwa [hset] at hmark

theorem poissonDirichletOne_discardedMass_tendsto : ListTailsSpec.discardedMassTendstoStatement := by
  intro ε hε
  have hupper : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ / ε)) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    have hcont : Continuous (fun δ : ℝ => ENNReal.ofReal (δ / ε)) :=
      ENNReal.continuous_ofReal.comp (continuous_id.div_const ε)
    simpa only [zero_div, ENNReal.ofReal_zero] using
      hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[Ioo (0 : ℝ) 1] 0 ≤ 𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioo 0 1)] with δ hδ
  exact poissonDirichletOne_discardedMass_bound δ ε hδ.1 hδ.2 hε

theorem rankedEntry_le_cutoff : ListTailsSpec.rankedEntryLeCutoffStatement := by
  intro a δ hn ha hm hδ k hk
  have hs : ((k : ℝ) + 1) * a k ≤ 1 := by
    calc
      ((k : ℝ) + 1) * a k = ∑ _i ∈ Finset.range (k + 1), a k := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), a i :=
        Finset.sum_le_sum fun i hi => ha (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ ≤ ∑' i, a i := (lp.memℓp a).summable_of_one.sum_le_tsum _ fun i _ => hn i
      _ ≤ 1 := hm
  have hfloor : 1 / δ < (k : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add_left (Nat.cast_le.mpr hk) 1)
  by_contra! hc
  have hprod : 1 < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp hfloor
  exact (not_lt_of_ge hs) (hprod.trans_le (mul_le_mul_of_nonneg_left hc.le (by positivity)))

end
end ShiftLimits
