import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ShiftLimits

noncomputable section

abbrev LengthSequence := ListsSpec.LengthSequence

abbrev packLengths := ListsSpec.packLengths
abbrev rankedLength := ListsSpec.rankedLength
abbrev rankedLengths := ListsSpec.rankedLengths
abbrev primeFactorLengthsAt := ListsSpec.primeFactorLengthsAt
abbrev primeFactorLengths := ListsSpec.primeFactorLengths
abbrev stickUniform := ListsSpec.stickUniform
abbrev stickInputs := ListsSpec.stickInputs
abbrev stickRemainder := ListsSpec.stickRemainder
abbrev stickLengths := ListsSpec.stickLengths
abbrev poissonDirichletOne := ListsSpec.poissonDirichletOne
abbrev truncateLengths := ListsSpec.truncateLengths
abbrev lengthTupleMeasure := ListsSpec.lengthTupleMeasure

private instance (s : ℕ) : Countable (Fin s ↪ ℕ) :=
  Function.Injective.countable
    (f := fun e : Fin s ↪ ℕ => (e : Fin s → ℕ)) DFunLike.coe_injective

theorem packLengths_apply {a : ℕ → ℝ} (ha : Memℓp a 1) (i : ℕ) :
    packLengths a i = a i := by
  simp [ListsSpec.packLengths, ha]

private theorem measurableSet_memLengthSequence {α : Type*} [MeasurableSpace α]
    {f : α → ℕ → ℝ} (hf : ∀ i, Measurable fun x => f x i) :
    MeasurableSet {x | Memℓp (f x) 1} := by
  have h : {x | Memℓp (f x) 1} =
      ⋃ m : ℕ, ⋂ s : Finset ℕ, {x | ∑ i ∈ s, ‖f x i‖ ≤ (m : ℝ)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    rw [memℓp_gen_iff'' (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    constructor
    · rintro ⟨C, -, hC⟩
      obtain ⟨m, hm⟩ := exists_nat_ge C
      exact ⟨m, fun s => (hC s).trans hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, Nat.cast_nonneg m, hm⟩
  rw [h]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun s =>
    measurableSet_le (s.measurable_fun_sum fun i _ => (hf i).norm) measurable_const

private theorem measurable_length_eval (i : ℕ) :
    Measurable (fun a : LengthSequence => a i) :=
  (lp.lipschitzWith_one_eval 1 i).continuous.measurable

/-- For ℓ¹-valued maps, measurability of every coordinate implies measurability
for the norm Borel space by taking limits of the finite partial sequences. -/
theorem measurable_lengthSequence_of_eval {α : Type*} [MeasurableSpace α]
    {f : α → LengthSequence} (hf : ∀ i, Measurable fun x => f x i) :
    Measurable f := by
  apply measurable_of_tendsto_metrizable
    (f := fun n x => ∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 1 i (f x i))
  · intro n
    rw [show (fun x => ∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 1 i (f x i)) =
        (fun v : Fin n → ℝ => ∑ i : Fin n, lp.single (E := fun _ : ℕ => ℝ) 1 (i : ℕ) (v i)) ∘
          (fun x i => f x (i : ℕ)) by
      funext x
      exact (Fin.sum_univ_eq_sum_range _ n).symm]
    have hc : Continuous (fun v : Fin n → ℝ => ∑ i : Fin n, lp.single (E := fun _ : ℕ => ℝ) 1 (i : ℕ) (v i)) :=
      continuous_finsetSum _ fun i _ => by
        change Continuous ((lp.single (E := fun _ : ℕ => ℝ) 1 (i : ℕ)) ∘
          (fun v : Fin n → ℝ => v i))
        exact (lp.isometry_single (i : ℕ)).continuous.comp (continuous_apply i)
    exact hc.measurable.comp (Measurable.of_eval fun i => hf i)
  · rw [tendsto_pi_nhds]
    intro x
    exact (lp.hasSum_single (by simp) (f x)).tendsto_sum_nat

theorem measurable_packLengths : Measurable packLengths := by
  apply measurable_lengthSequence_of_eval
  intro i
  classical
  change Measurable fun a : ℕ → ℝ => (ListsSpec.packLengths a) i
  have h : MeasurableSet {a : ℕ → ℝ | Memℓp a 1} :=
    measurableSet_memLengthSequence (f := id) measurable_pi_apply
  have hm : Measurable (fun a : ℕ → ℝ => if Memℓp a 1 then a i else 0) :=
    Measurable.ite h (measurable_pi_apply i) measurable_const
  convert hm using 1
  ext a
  by_cases ha : Memℓp a 1 <;> simp [ListsSpec.packLengths, ha]

theorem measurable_rankedLength (k : ℕ) :
    Measurable (fun a => rankedLength a k) := by
  exact ENNReal.measurable_toReal.comp
    (Measurable.iSup fun e => Measurable.iInf fun j =>
      ENNReal.measurable_ofReal.comp (measurable_pi_apply (e j)))

/-- The rank is above a nonnegative threshold exactly when sufficiently
many distinct input indices are above it. -/
theorem lt_rankedLength_iff {a : ℕ → ℝ} (ha : Memℓp a 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t < rankedLength a k ↔ ∃ e : Fin (k + 1) ↪ ℕ, ∀ j, t < a (e j) := by
  let x : LengthSequence := ⟨a, ha⟩
  have hb : (⨆ e : Fin (k + 1) ↪ ℕ, ⨅ j : Fin (k + 1),
      ENNReal.ofReal (a (e j))) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ‖x‖)
      ENNReal.ofReal_ne_top (iSup_le fun e => ?_)
    exact (iInf_le _ 0).trans (ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (lp.norm_apply_le_norm one_ne_zero x (e 0))))
  change t < (⨆ e : Fin (k + 1) ↪ ℕ, ⨅ j : Fin (k + 1),
    ENNReal.ofReal (a (e j))).toReal ↔ _
  rw [← ENNReal.ofReal_lt_iff_lt_toReal ht hb, lt_iSup_iff]
  apply exists_congr
  intro e
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
    (f := fun j => ENNReal.ofReal (a (e j)))
  have hpoint (j : Fin (k + 1)) :
      ENNReal.ofReal t < ENNReal.ofReal (a (e j)) ↔ t < a (e j) := by
    by_cases hj : 0 < a (e j)
    · exact ENNReal.ofReal_lt_ofReal_iff hj
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hj), not_lt.mpr ((le_of_not_gt hj).trans ht)]
  exact ⟨fun h j => (hpoint j).mp (h.trans_le (iInf_le _ j)),
    fun h => hi ▸ (hpoint i).mpr (h i)⟩

/-- Packing the order statistics uses their actual coordinates on all
nonnegative summable inputs. -/
theorem rankedLength_memℓp {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) : Memℓp (rankedLength a) 1 := by
  have hs : Summable a := ha.summable_of_one
  have hsum (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
      ∃ s : Finset ℕ, s.card = n ∧
        ∑ i ∈ Finset.range n, rankedLength a i ≤ (∑ i ∈ s, a i) + n * ε := by
    induction n with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨s, hcard, hbound⟩ := ih
      let t := rankedLength a n - ε
      have he : ∃ e : Fin (n + 1) ↪ ℕ, ∀ j, t < a (e j) := by
        by_cases ht : 0 ≤ t
        · exact (lt_rankedLength_iff ha ht n).mp (sub_lt_self _ hε)
        · exact ⟨Fin.valEmbedding, fun j => (lt_of_not_ge ht).trans_le (hn j)⟩
      obtain ⟨e, he⟩ := he
      have hex : ∃ j, e j ∉ s := by
        by_contra! h
        have hsub : Finset.univ.image e ⊆ s := by
          intro i hi
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
          exact h j
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ,
          Fintype.card_fin, hcard] at this
        omega
      obtain ⟨j, hj⟩ := hex
      refine ⟨insert (e j) s, by simp [hj, hcard], ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_insert hj, Nat.cast_succ]
      have hj' := he j
      dsimp [t] at hj'
      linarith
  have hnonneg (i : ℕ) : 0 ≤ rankedLength a i := ENNReal.toReal_nonneg
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  apply summable_of_sum_range_le (c := ∑' i, a i) hnonneg
  intro n
  apply le_of_forall_pos_le_add
  intro ε hε
  have hden : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨s, -, hs'⟩ := hsum (ε / (n + 1)) (div_pos hε hden) n
  have hfrac : (n : ℝ) * (ε / (n + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  exact hs'.trans (add_le_add (hs.sum_le_tsum s fun i _ => hn i) hfrac)

theorem rankedLengths_apply {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) (i : ℕ) :
    rankedLengths a i = rankedLength a i :=
  packLengths_apply (rankedLength_memℓp ha hn) i

theorem measurable_rankedLengths : Measurable rankedLengths :=
  measurable_packLengths.comp (Measurable.of_eval measurable_rankedLength)

theorem measurable_stickLengths : Measurable stickLengths := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply i).mul
    ((Finset.range i).measurable_fun_prod fun j _ =>
      measurable_const.sub (measurable_pi_apply j))

theorem ae_stickInputs_mem_openUnitInterval :
    ∀ᵐ v ∂(stickInputs : Measure (ℕ → ℝ)), ∀ i, v i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  change ∀ᵐ v ∂Measure.infinitePi (fun _ : ℕ => (stickUniform : Measure ℝ)),
    v i ∈ Set.Ioo (0 : ℝ) 1
  have he := measurePreserving_eval_infinitePi (fun _ : ℕ => (stickUniform : Measure ℝ)) i
  apply ae_of_ae_map he.measurable.aemeasurable
  rw [he.map_eq]
  exact ae_restrict_mem measurableSet_Ioo

theorem sum_stickLengths_add_remainder (v : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, stickLengths v i) + stickRemainder v n = 1 := by
  induction n with
  | zero => simp [ListsSpec.stickRemainder]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    change (∑ i ∈ Finset.range n, stickLengths v i) + v n * stickRemainder v n +
      (∏ j ∈ Finset.range (n + 1), (1 - v j)) = 1
    rw [Finset.prod_range_succ]
    change _ + _ + stickRemainder v n * (1 - v n) = _
    linarith only [ih, mul_sub (stickRemainder v n) 1 (v n),
      mul_comm (stickRemainder v n) (v n), mul_one (stickRemainder v n)]

theorem stickLengths_nonneg {v : ℕ → ℝ}
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) : 0 ≤ stickLengths v i :=
  mul_nonneg (hv i).1 (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hv j).2)

theorem stickLengths_memℓp {v : ℕ → ℝ}
    (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1) : Memℓp (stickLengths v) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (stickLengths_nonneg hv _)]
  apply summable_of_sum_range_le (stickLengths_nonneg hv) (c := 1)
  intro n
  have h : 0 ≤ stickRemainder v n :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hv i).2
  linarith only [h, sum_stickLengths_add_remainder v n]

theorem poissonDirichletOne_apply {S : Set LengthSequence} (hS : MeasurableSet S) :
    (poissonDirichletOne : Measure LengthSequence) S =
      (stickInputs : Measure (ℕ → ℝ)) {v | rankedLengths (stickLengths v) ∈ S} :=
  ProbabilityMeasure.map_apply' _ (measurable_rankedLengths.comp measurable_stickLengths).aemeasurable hS

theorem measurable_truncateLengths (δ : ℝ) : Measurable (truncateLengths δ) := by
  apply measurable_packLengths.comp
  apply Measurable.of_eval
  intro i
  classical
  exact (measurable_length_eval i).piecewise
    (measurableSet_lt measurable_const (measurable_length_eval i)) measurable_const

theorem truncateLengths_apply (δ : ℝ) (a : LengthSequence) (i : ℕ) :
    truncateLengths δ a i = if δ < a i then a i else 0 := by
  apply packLengths_apply
  exact (lp.memℓp a).mono' fun j => by split <;> simp

@[simp] theorem primeFactorLengths_one : primeFactorLengths 1 = 0 := by
  have h : rankedLength (fun _ => 0) = fun _ => 0 := by
    funext i
    simp [ListsSpec.rankedLength]
  simp [ListsSpec.primeFactorLengths, ListsSpec.primeFactorLengthsAt,
    ListsSpec.rankedLengths, show ListsSpec.rankedLength (fun _ => 0) = _ from h,
    ListsSpec.packLengths]
  intro _
  rfl

theorem measurable_lengthTupleMeasure_apply (δ : ℝ) (s : ℕ)
    {S : Set (Fin s → ℝ)} (hS : MeasurableSet S) :
    Measurable (fun a => lengthTupleMeasure δ s a S) := by
  classical
  simp only [ListsSpec.lengthTupleMeasure, Measure.sum_apply _ hS]
  apply Measurable.tsum
  intro e
  have ht : Measurable fun a : LengthSequence => fun i : Fin s => a (e i) :=
    Measurable.of_eval fun i => measurable_length_eval (e i)
  have he : MeasurableSet {a : LengthSequence | ∀ i : Fin s, δ < a (e i)} := by
    rw [show {a : LengthSequence | ∀ i : Fin s, δ < a (e i)} =
      ⋂ i : Fin s, {a : LengthSequence | δ < a (e i)} by ext; simp]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt measurable_const (measurable_length_eval (e i))
  have hm : Measurable fun a : LengthSequence =>
      if ∀ i : Fin s, δ < a (e i) then S.indicator (1 : (Fin s → ℝ) → ℝ≥0∞)
        (fun i => a (e i)) else 0 :=
    Measurable.ite he ((measurable_const.indicator hS).comp ht) measurable_const
  convert hm using 1
  ext a
  by_cases h : ∀ i, δ < a (e i) <;> simp [h, Measure.dirac_apply' _ hS]

theorem lengthTupleMeasure_isFinite {δ : ℝ} (hδ : 0 < δ) (s : ℕ)
    (a : LengthSequence) : IsFiniteMeasure (lengthTupleMeasure δ s a) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (lp.memℓp a).summable_of_one.tendsto_atTop_zero).2 δ hδ)
  let T : Set (Fin s ↪ ℕ) := {e | ∀ i : Fin s, δ < a (e i)}
  have ht (e : T) (i : Fin s) : e.1 i < N := by
    by_contra! h
    exact (not_lt_of_ge (hN (e.1 i) h).le) (e.2 i)
  let f (e : T) (i : Fin s) : Fin N := ⟨e.1 i, ht e i⟩
  let : Finite T := Finite.of_injective f fun e e' h => by
    apply Subtype.ext
    exact DFunLike.ext _ _ fun i => congrArg Fin.val (congrFun h i)
  let F := (Set.toFinite T).toFinset
  constructor
  have huniv : MeasurableSet (Set.univ : Set (Fin s → ℝ)) := MeasurableSet.univ
  simp only [ListsSpec.lengthTupleMeasure, Measure.sum_apply _ huniv]
  rw [tsum_eq_sum (s := F) (by
    intro e he
    have h : ¬ ∀ i : Fin s, δ < a (e i) := by simpa [F, T] using he
    simp [h])]
  exact ENNReal.sum_lt_top.mpr fun e _ => by
    by_cases h : ∀ i : Fin s, δ < a (e i) <;> simp [h]

@[simp] theorem lengthTupleMeasure_zero (δ : ℝ) (a : LengthSequence) :
    lengthTupleMeasure δ 0 a = Measure.dirac (fun i => Fin.elim0 i) := by
  classical
  let : Unique (Fin 0 ↪ ℕ) :=
    ⟨⟨Fin.valEmbedding⟩, fun e => DFunLike.ext e Fin.valEmbedding (fun i => Fin.elim0 i)⟩
  ext S hS
  simp [ListsSpec.lengthTupleMeasure, hS]
  congr 1
  exact Subsingleton.elim _ _

end

end ShiftLimits
