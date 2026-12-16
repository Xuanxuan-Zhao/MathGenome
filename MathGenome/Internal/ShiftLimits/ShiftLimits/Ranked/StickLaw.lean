import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.RankMeasurable
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.StickLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

abbrev stickTupleSum := StickLawSpec.tupleSum

local notation "μ" => (stickInputs : Measure (ℕ → ℝ))
local notation "ν" => (stickUniform : Measure ℝ)

theorem stickRemainder_eq : StickLawSpec.remainderStatement := by
  intro v j
  change 1 - _ = stickRemainder v j
  linarith only [sum_stickLengths_add_remainder v j]

private theorem integral_uniform_complement : (∫ t, 1 - t ∂ν) = (1 / 2 : ℝ) := by
  change (∫ t in Ioo (0 : ℝ) 1, (1 - t)) = _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
  norm_num

private theorem indep_stickInputs : iIndepFun (fun i (v : ℕ → ℝ) => v i) μ :=
  iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

theorem integral_stickRemainder : StickLawSpec.meanRemainderStatement := by
  intro j
  have h := (indep_stickInputs.comp (fun _ (t : ℝ) => 1 - t) (by fun_prop)).precomp
    (Subtype.val_injective (p := fun i => i ∈ Finset.range j))
  change (∫ v, ∏ i ∈ Finset.range j, (1 - v i) ∂μ) = _
  conv_lhs =>
    enter [2, v]
    rw [← Finset.prod_attach]
  change (∫ v, ∏ i : (Finset.range j), ((fun t : ℝ => 1 - t) ∘ fun w : ℕ → ℝ => w i) v ∂μ) = _
  have hme (i : ℕ) : Measurable (fun v : ℕ → ℝ => 1 - v i) :=
    measurable_const.sub (measurable_pi_apply i)
  rw [h.integral_fun_prod_eq_prod_integral (fun i => (hme i).aestronglyMeasurable)]
  have hm (i : ℕ) : (∫ v, 1 - v i ∂μ) = 1 / 2 := by
    let e := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
    have hsub : Measurable (fun t : ℝ => 1 - t) := measurable_const.sub measurable_id
    have hh : (∫ t, 1 - t ∂(μ).map (fun v => v i)) = ∫ v, 1 - v i ∂μ :=
      integral_map e.measurable.aemeasurable hsub.aestronglyMeasurable
    have hmapi : (μ).map (fun v => v i) = ν := Measure.infinitePi_map_eval (fun _ : ℕ => ν) i
    rw [hmapi] at hh
    exact hh.symm.trans integral_uniform_complement
  simp [hm]

private theorem ae_stickInputs_mem_closedUnitInterval :
    ∀ᵐ v ∂μ, ∀ i, v i ∈ Icc (0 : ℝ) 1 :=
  ae_stickInputs_mem_openUnitInterval.mono fun _ hv i => Ioo_subset_Icc_self (hv i)

private theorem stickRemainder_nonneg {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ stickRemainder v j :=
  Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hv i).2

private theorem stickRemainder_antitone {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) :
    Antitone (stickRemainder v) := by
  apply antitone_nat_of_succ_le
  intro j
  simp only [ListsSpec.stickRemainder, Finset.prod_range_succ]
  exact mul_le_of_le_one_right (stickRemainder_nonneg hv j) (by linarith [(hv j).1])

private theorem measurable_stickRemainder (j : ℕ) :
    Measurable (fun v => stickRemainder v j) :=
  (Finset.range j).measurable_fun_prod fun i _ => measurable_const.sub (measurable_pi_apply i)

theorem ae_tsum_stickLengths : StickLawSpec.totalAllocatedStatement := by
  have hi (j : ℕ) : Integrable (fun v => stickRemainder v j) μ := by
    apply (integrable_const (1 : ℝ)).mono (measurable_stickRemainder j).aestronglyMeasurable
    filter_upwards [ae_stickInputs_mem_closedUnitInterval] with v hv
    have h := stickRemainder_antitone hv (Nat.zero_le j)
    rw [Real.norm_eq_abs, abs_of_nonneg (stickRemainder_nonneg hv j), norm_one]
    exact h.trans_eq (by rfl)
  have hlim : ∀ᵐ v ∂μ, Tendsto (stickRemainder v) atTop (𝓝 0) := by
    apply tendsto_of_integral_tendsto_of_antitone (F := fun _ => (0 : ℝ)) hi (integrable_const _)
    · simp only [integral_zero]
      have hm : ∀ j : ℕ, (∫ v, stickRemainder v j ∂μ) = (1 / 2 : ℝ) ^ j :=
        integral_stickRemainder
      simp_rw [hm]
      exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    · exact ae_stickInputs_mem_closedUnitInterval.mono fun _ => stickRemainder_antitone
    · exact ae_stickInputs_mem_closedUnitInterval.mono fun _ => stickRemainder_nonneg
  filter_upwards [ae_stickInputs_mem_closedUnitInterval, hlim] with v hv hl
  have hs : Summable (stickLengths v) := by
    have h := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mp (stickLengths_memℓp hv)
    simpa [Real.norm_eq_abs, abs_of_nonneg (stickLengths_nonneg hv _)] using h
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  convert tendsto_const_nhds.sub hl (a := (1 : ℝ)) using 1
  · funext j
    linarith only [sum_stickLengths_add_remainder v j]
  · simp

theorem poissonDirichletOne_mass_one : StickLawSpec.poissonDirichletMassStatement := by
  have hm (i : ℕ) : Measurable (fun a : LengthSequence => a i) := by
    exact (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  change (poissonDirichletOne : Measure LengthSequence) {a | (∑' i, a i) = 1} = 1
  rw [poissonDirichletOne_apply (measurableSet_eq_fun (Measurable.tsum hm) measurable_const)]
  refine Eq.trans (measure_congr ?_) (measure_univ : μ Set.univ = 1)
  apply ae_eq_univ.mpr
  filter_upwards [ae_stickInputs_mem_closedUnitInterval, ae_tsum_stickLengths] with v hv hs
  exact (tsum_rankedLengths (stickLengths_memℓp hv) (stickLengths_nonneg hv)).trans hs

private theorem measurable_stickTail : Measurable (fun (v : ℕ → ℝ) (i : ℕ) => v (i + 1)) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + 1)

private theorem map_stickHead_tail :
    (μ).map (fun v => (v 0, fun i : ℕ => v (i + 1))) = (ν).prod μ := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {i | i ≠ 0}
  have hST : Disjoint S T := by simp [S, T]
  have h := indep_stickInputs.indepFun_set S T hST (fun i => measurable_pi_apply i)
  let h0 : S := ⟨0, by simp [S]⟩
  let h1 (i : ℕ) : T := ⟨i + 1, by simp [T]⟩
  have hind : IndepFun (fun v : ℕ → ℝ => v 0) (fun v (i : ℕ) => v (i + 1)) μ :=
    h.comp (measurable_pi_apply h0) (Measurable.of_eval fun i => measurable_pi_apply (h1 i))
  have he : (μ).map (fun v => v 0) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0
  have ht : (μ).map (fun v i => v (i + 1)) = μ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν)
      (f := fun i : ℕ => i + 1) (by intro i j hij; exact Nat.succ.inj hij)
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    measurable_stickTail.aemeasurable, he, ht]

private theorem stickLength_zero (v : ℕ → ℝ) : stickLengths v 0 = v 0 := by
  simp [ListsSpec.stickLengths, ListsSpec.stickRemainder]

private theorem stickLength_succ (v : ℕ → ℝ) (i : ℕ) :
    stickLengths v (i + 1) = (1 - v 0) * stickLengths (fun j => v (j + 1)) i := by
  have h (j : ℕ) : stickRemainder v (j + 1) = (1 - v 0) *
      stickRemainder (fun k => v (k + 1)) j := by
    induction j with
    | zero => simp [ListsSpec.stickRemainder]
    | succ j ih =>
      simp only [ListsSpec.stickRemainder, Finset.prod_range_succ] at ih ⊢
      linear_combination (1 - v (j + 1)) * ih
  change v (i + 1) * stickRemainder v (i + 1) = _
  rw [h]
  simp only [ListsSpec.stickLengths]
  ring

theorem stickLengths_tailLaw : StickLawSpec.tailLawStatement := by
  change (μ).map (fun v => (stickLengths v 0, stickLengths (fun i => v (i + 1)))) =
      (ν).prod ((μ).map stickLengths) ∧
    ∀ v i, stickLengths v (i + 1) = (1 - stickLengths v 0) * stickLengths (fun j => v (j + 1)) i
  constructor
  · simp_rw [stickLength_zero]
    rw [show (fun v : ℕ → ℝ => (v 0, stickLengths (fun i => v (i + 1)))) =
        Prod.map id stickLengths ∘ (fun v => (v 0, fun i => v (i + 1))) from rfl,
      ← Measure.map_map (measurable_id.prodMap measurable_stickLengths) ((measurable_pi_apply 0).prodMk measurable_stickTail),
      map_stickHead_tail, ← Measure.map_prod_map ν μ measurable_id
        measurable_stickLengths, Measure.map_id]
  · intro v i
    rw [stickLength_zero, stickLength_succ]

theorem stickTupleSum_zero : StickLawSpec.tupleZeroStatement := by
  intro a f
  change (∑' e : Fin 0 ↪ ℕ, f (fun i => a (e i))) = _
  let e : Fin 0 ↪ ℕ := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  rw [tsum_eq_single e]
  · congr 1
    funext i
    exact Fin.elim0 i
  · exact fun e' he' => (he' (by ext i; exact Fin.elim0 i)).elim

private def succEmbedding : ℕ ↪ ℕ :=
  ⟨Nat.succ, Nat.succ_injective⟩

private def insertZero {s : ℕ} (k : Fin (s + 1)) (e : Fin s ↪ ℕ) : Fin (s + 1) ↪ ℕ where
  toFun := k.insertNth 0 (fun i => (e i).succ)
  inj' := by
    intro i j
    refine k.succAboveCases ?_ (fun i => ?_) i
    · refine k.succAboveCases ?_ (fun j => ?_) j <;> simp
    · refine k.succAboveCases ?_ (fun j => ?_) j
      · simp
      · simpa only [Fin.insertNth_apply_succAbove, Nat.succ.injEq, e.injective.eq_iff]
          using fun h : i = j => congrArg k.succAbove h

@[simp] private theorem insertZero_at {s : ℕ} (k : Fin (s + 1)) (e : Fin s ↪ ℕ) :
    insertZero k e k = 0 := by
  change @Fin.insertNth s (fun _ => ℕ) k 0 (fun i => (e i).succ) k = 0
  simp

@[simp] private theorem insertZero_above {s : ℕ} (k : Fin (s + 1)) (e : Fin s ↪ ℕ) (i : Fin s) :
    insertZero k e (k.succAbove i) = (e i).succ := by
  change @Fin.insertNth s (fun _ => ℕ) k 0 (fun i => (e i).succ) (k.succAbove i) = (e i).succ
  simp

private theorem insertZero_eq_zero_iff {s : ℕ} (k : Fin (s + 1)) (e : Fin s ↪ ℕ)
    (i : Fin (s + 1)) : insertZero k e i = 0 ↔ i = k := by
  refine k.succAboveCases (by simp) (fun j => by simp [Fin.succAbove_ne]) i

private def stickTupleIndexEquiv (s : ℕ) :
    ((Fin (s + 1) ↪ ℕ) ⊕ (Fin (s + 1) × (Fin s ↪ ℕ))) ≃ (Fin (s + 1) ↪ ℕ) := by
  let F : ((Fin (s + 1) ↪ ℕ) ⊕ (Fin (s + 1) × (Fin s ↪ ℕ))) → (Fin (s + 1) ↪ ℕ) :=
    Sum.elim (fun e => e.trans succEmbedding) (fun p => insertZero p.1 p.2)
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro a b hab
    rcases a with e | ⟨k, e⟩ <;> rcases b with d | ⟨l, d⟩
    · congr 1
      ext i
      exact Nat.succ.inj (congrArg (fun g : Fin (s + 1) ↪ ℕ => g i) hab)
    · have h : (e l).succ = 0 := by
        simpa [F, succEmbedding] using congrArg (fun g : Fin (s + 1) ↪ ℕ => g l) hab
      omega
    · have h : (d k).succ = 0 := by
        simpa [F, succEmbedding] using congrArg (fun g : Fin (s + 1) ↪ ℕ => g k) hab.symm
      omega
    · have hk : k = l := (insertZero_eq_zero_iff l d k).mp (by
        simpa [F] using congrArg (fun g : Fin (s + 1) ↪ ℕ => g k) hab.symm)
      subst l
      congr 2
      ext i
      simpa [F] using congrArg (fun g : Fin (s + 1) ↪ ℕ => g (k.succAbove i)) hab
  · intro e
    by_cases h : ∃ k, e k = 0
    · obtain ⟨k, hk⟩ := h
      have hp (i : Fin s) : 0 < e (k.succAbove i) := by
        by_contra! hle
        exact Fin.succAbove_ne k i (e.injective ((Nat.eq_zero_of_le_zero hle).trans hk.symm))
      let d : Fin s ↪ ℕ := ⟨fun i => e (k.succAbove i) - 1, by
        intro i j hij
        apply Fin.succAbove_right_injective (p := k)
        apply e.injective
        have := hp i
        have := hp j
        dsimp at hij
        omega⟩
      refine ⟨.inr (k, d), ?_⟩
      ext i
      refine k.succAboveCases ?_ (fun j => ?_) i
      · simpa [F] using hk.symm
      · change insertZero k d (k.succAbove j) = _
        rw [insertZero_above]
        exact Nat.sub_add_cancel (hp j)
    · have hp (i : Fin (s + 1)) : 0 < e i := Nat.pos_of_ne_zero fun hi => h ⟨i, hi⟩
      let d : Fin (s + 1) ↪ ℕ := ⟨fun i => e i - 1, by
        intro i j hij
        apply e.injective
        have := hp i
        have := hp j
        dsimp at hij
        omega⟩
      refine ⟨.inl d, ?_⟩
      ext i
      exact Nat.sub_add_cancel (hp i)

private theorem stickTupleSum_succ (s : ℕ) (a : ℕ → ℝ) (f : (Fin (s + 1) → ℝ) → ℝ≥0∞) :
    stickTupleSum (s + 1) a f =
      stickTupleSum (s + 1) (fun i => a (i + 1)) f +
        ∑ k : Fin (s + 1), stickTupleSum s (fun i => a (i + 1))
          (fun x => f (k.insertNth (a 0) x)) := by
  change (∑' e : Fin (s + 1) ↪ ℕ, f (fun i => a (e i))) = _
  rw [← (stickTupleIndexEquiv s).tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable,
    ENNReal.tsum_prod']
  simp only [tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply tsum_congr
  intro e
  congr 1
  funext i
  change a (insertZero k e i) = @Fin.insertNth s (fun _ => ℝ) k (a 0) (fun i => a (e i + 1)) i
  exact k.succAboveCases (by simp) (fun j => by simp) i

private theorem measurable_tupleSum {Ω : Type*} [MeasurableSpace Ω] (s : ℕ)
    {a : Ω → ℕ → ℝ} (ha : Measurable a) {f : (Fin s → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun w => stickTupleSum s (a w) f) :=
  Measurable.tsum fun e => hf.comp (Measurable.of_eval fun i => (measurable_pi_apply (e i)).comp ha)

theorem lintegral_stickTupleSum_succ : StickLawSpec.tupleRecursionStatement := by
  intro s f hf
  let g (p : ℝ × (ℕ → ℝ)) : ℝ≥0∞ :=
    stickTupleSum (s + 1) (fun i => (1 - p.1) * stickLengths p.2 i) f +
      ∑ k : Fin (s + 1), stickTupleSum s (fun i => (1 - p.1) * stickLengths p.2 i)
        (fun x => f (k.insertNth p.1 x))
  have hg : Measurable g := by
    have ha : Measurable (fun (p : ℝ × (ℕ → ℝ)) (i : ℕ) => (1 - p.1) * stickLengths p.2 i) :=
      Measurable.of_eval fun i => (measurable_const.sub measurable_fst).mul
        ((measurable_pi_apply i).comp (measurable_stickLengths.comp measurable_snd))
    refine (measurable_tupleSum _ ha hf).add (Finset.measurable_fun_sum _ fun k _ => ?_)
    refine Measurable.tsum fun e => hf.comp (Measurable.of_eval fun i => ?_)
    refine k.succAboveCases ?_ (fun j => ?_) i
    · simpa only [Fin.insertNth_apply_same] using measurable_fst
    · simpa only [Fin.insertNth_apply_succAbove, Function.comp_def] using
        (measurable_pi_apply (e j)).comp ha
  change (∫⁻ v, stickTupleSum (s + 1) (stickLengths v) f ∂μ) = ∫⁻ t, ∫⁻ v, g (t, v) ∂μ ∂ν
  rw [← lintegral_prod g hg.aemeasurable, ← map_stickHead_tail,
    lintegral_map hg ((measurable_pi_apply 0).prodMk measurable_stickTail)]
  congr 1
  funext v
  rw [stickTupleSum_succ]
  simp_rw [stickLength_zero, stickLength_succ]
  rfl

private theorem tupleSum_eq_positive (s : ℕ) (a : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (f : (Fin s → ℝ) → ℝ≥0∞) (hf : ∀ x, (∃ i, x i ≤ δ) → f x = 0) :
    stickTupleSum s a f = ∑' e : Fin s ↪ {j : ℕ // 0 < a j}, f (fun i => a (e i)) := by
  let E (e : Fin s ↪ {j : ℕ // 0 < a j}) : Fin s ↪ ℕ :=
    e.trans ⟨Subtype.val, Subtype.val_injective⟩
  change (∑' e : Fin s ↪ ℕ, f (fun i => a (e i))) = _
  symm
  refine Function.Injective.tsum_eq (g := E) (f := fun (e : Fin s ↪ ℕ) => f (fun i => a (e i)))
    ?_ ?_
  · intro e d h
    ext i
    exact congrArg (fun t : Fin s ↪ ℕ => t i) h
  · intro e he
    have hp (i : Fin s) : 0 < a (e i) := by
      by_contra! hn
      exact he (hf _ ⟨i, hn.trans hδ.le⟩)
    exact ⟨⟨fun i => ⟨e i, hp i⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩, rfl⟩

theorem lintegral_rankedLengthTupleMeasure : StickLawSpec.rankedTupleStatement := by
  intro δ s a f hδ ha hn hf hs
  change (∫⁻ x, f x ∂lengthTupleMeasure δ s (rankedLengths a)) = stickTupleSum s a f
  classical
  simp only [ListsSpec.lengthTupleMeasure, lintegral_sum_measure]
  trans stickTupleSum s (fun i => rankedLengths a i) f
  · apply tsum_congr
    intro e
    split_ifs with h
    · exact lintegral_dirac' _ hf
    · rw [lintegral_zero_measure, hs _]
      push Not at h
      exact h
  · rw [tupleSum_eq_positive s _ δ hδ f hs, tupleSum_eq_positive s a δ hδ f hs]
    obtain ⟨E, hE⟩ := rankedLengths_positive_equiv ha hn
    rw [← ((Equiv.refl (Fin s)).embeddingCongr E).tsum_eq]
    exact tsum_congr fun e => congrArg f (funext fun i => hE (e i))

end

end ShiftLimits
