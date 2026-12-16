import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.Grouping
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.EmpiricalGap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.SetTheory.Cardinal.NatCard
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ShiftLimits
open EmpiricalGapSpec
noncomputable section

private theorem tableLaw_map {ι E F : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E] [MeasurableSpace F]
    (x : ι → E) {f : E → F} (hf : Measurable f) :
    (tableLaw x).map f = tableLaw (f ∘ x) := by
  apply Subtype.ext
  exact Measure.map_map hf (measurable_of_finite x)

private theorem table_mass {ι E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E] (x : ι → E) (s : Set E)
    (hs : MeasurableSet s) : by
  classical
  exact (tableLaw x : Measure E) s =
      ((Finset.univ.filter (fun i => x i ∈ s)).card : ℝ≥0∞) / Fintype.card ι := by
  classical
  change Measure.map x (uniformOn (univ : Set ι)) s = _
  rw [Measure.map_apply (measurable_of_finite x) hs]
  rw [uniformOn_univ]
  let S := Finset.univ.filter fun i => x i ∈ s
  have hS : x ⁻¹' s = (S : Set ι) := by
    ext i
    simp [S]
  rw [hS, Measure.count_apply_finset' S.measurableSet]


private theorem table_frequency {ι E : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace E] (x : ι → E) (s : Set E)
    (hs : MeasurableSet s) : (tableLaw x : Measure E).real s =
      frequency (fun i => x i ∈ s) := by
  rw [measureReal_def, table_mass x s hs, ENNReal.toReal_div]
  simp [frequency]

theorem tableLaw_frequency : tableLawFrequencyStatement := by
  intro ι E _ _ _ _ _ x s hs
  exact table_frequency x s hs

theorem prefix_table : prefixTableStatement := by
  intro a N m
  classical
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  let f : Fin (N : ℕ) → ℕ := fun i => i.val + 1
  have hmap : tableLaw f = uniformPrefix N := by
    apply Subtype.ext
    apply Measure.ext_of_singleton
    intro t
    have hIcc : Set.Icc 1 (N : ℕ) = ↑(Finset.Icc 1 (N : ℕ)) := by simp
    change (tableLaw f : Measure ℕ) {t} = (uniformPrefix N : Measure ℕ) {t}
    rw [table_mass f {t} (measurableSet_singleton t)]
    change _ = uniformOn (Icc 1 (N : ℕ)) {t}
    rw [hIcc, ← Finset.coe_singleton, uniformOn_apply_finset]
    simp only [Nat.card_Icc, Nat.add_sub_cancel, Finset.coe_singleton]
    by_cases ht : t ∈ Set.Icc 1 (N : ℕ)
    · let i : Fin (N : ℕ) := ⟨t - 1, by have := ht.2; have := ht.1; omega⟩
      have hf : f i = t := by have := ht.1; dsimp [f, i]; omega
      have hfilter : (Finset.univ.filter fun j => f j ∈ ({t} : Set ℕ)) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
          Finset.mem_singleton]
        rw [← hf]
        exact ⟨fun h => Fin.ext (Nat.add_right_cancel h), congrArg f⟩
      have hinter : Finset.Icc 1 (N : ℕ) ∩ {t} = {t} := by
        exact Finset.inter_singleton_of_mem (Finset.mem_Icc.mpr ht)
      rw [hfilter, hinter]
      simp
    · have hfilter : (Finset.univ.filter fun j => f j ∈ ({t} : Set ℕ)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have he : f j = t := by simpa using hj
        apply ht
        rw [← he]
        exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt j.isLt⟩
      have hinter : Finset.Icc 1 (N : ℕ) ∩ {t} = ∅ :=
        Finset.inter_singleton_of_notMem (by simpa using ht)
      rw [hfilter, hinter]
      simp
  change ((uniformPrefix N).map (shiftedRow a)).map (word m) = _
  rw [← hmap, tableLaw_map f (measurable_of_countable _),
    tableLaw_map _ (f := word m) (measurable_pi_iff.mpr fun i => measurable_pi_apply ((i : ℕ) : ℤ))]
  rfl

private theorem tableJoint_of_grouping {n m : ℕ} [NeZero n] (x : Fin n → CircleWord m)
    (c : WordGrouping m) : groupingJointLaw (tableLaw x) c = tableJoint x (c.val ∘ x) :=
  tableLaw_map x (measurable_id.prodMk c.property.1)

private theorem assignment_extension {n m : ℕ} [NeZero n] {x : Fin n → CircleWord m}
    (c : Assignment x) : ∃ d : WordGrouping m, d.val ∘ x = c.val := by
  classical
  let d := Function.extend x c.val (fun _ => c.val 0)
  have he (i : Fin n) : d (x i) = c.val i := by
    change Function.extend x c.val (fun _ => c.val 0) (x i) = _
    rw [Function.extend_def]
    split_ifs with h
    · exact c.property _ _ (Classical.choose_spec h)
    · exact (h ⟨i, rfl⟩).elim
  have hout (w : CircleWord m) (hw : w ∉ range x) : d w = c.val 0 := by
    change Function.extend x c.val (fun _ => c.val 0) w = _
    rw [Function.extend_def, dite_eq_right (show ¬ ∃ i, x i = w from hw)]
  have hm : Measurable d := by
    apply measurable_of_measurable_on_compl_finite (range x) (finite_range x)
    have hconst : (fun w : ↥((range x)ᶜ) => d w.val) = fun _ => c.val 0 := by
      funext w
      exact hout w.val w.property
    change Measurable (fun w : ↥((range x)ᶜ) => d w.val)
    rw [hconst]
    exact measurable_const
  have hr : (range d).Finite := by
    apply (finite_range c.val).subset
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ range x
    · obtain ⟨i, rfl⟩ := hw
      exact ⟨i, (he i).symm⟩
    · exact ⟨0, (hout w hw).symm⟩
  exact ⟨⟨d, hm, hr⟩, funext he⟩

theorem finite_empirical_grouping : finiteGroupingStatement := by
  intro n m _ x
  constructor
  · simpa using Finite.card_range_le x
  · ext Γ
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨c.val ∘ x, fun i j h => congrArg c.val h⟩, (tableJoint_of_grouping x c).symm⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨d, hd⟩ := assignment_extension c
      exact ⟨d, (tableJoint_of_grouping x d).trans (congrArg (tableJoint x) hd)⟩

theorem empirical_grouping_infimum : tableInfimumStatement := by
  intro n m _ _ α k x
  have h := (finite_empirical_grouping x).2
  change sInf (range (GroupingSpec.groupingCost α k ∘ groupingJointLaw (tableLaw x))) =
    sInf (range (GroupingSpec.groupingCost α k ∘ fun c : Assignment x => tableJoint x c.val))
  rw [Set.range_comp, Set.range_comp]
  exact congrArg (fun s => sInf (GroupingSpec.groupingCost α k '' s)) h

theorem empirical_grid_minimum : finiteGridMinimumStatement := by
  intro n m _ _ α k x G hG
  obtain ⟨g, hg⟩ := hG
  let a : GridAssignment x G := ⟨⟨fun _ _ => g, fun _ _ _ => rfl⟩, fun _ _ => hg⟩
  let f : GridAssignment x G → Fin n → Fin m → ↥(G : Set Circle) :=
    fun c i j => ⟨c.val.val i j, c.property i j⟩
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    exact congrArg (fun e => (e i j).val) h
  have : Finite (GridAssignment x G) := Finite.of_injective f hf
  let cost (c : GridAssignment x G) := GroupingSpec.groupingCost α k (tableJoint x c.val.val)
  obtain ⟨c, _, hc⟩ := Set.exists_min_image univ cost Set.finite_univ (show (univ : Set (GridAssignment x G)).Nonempty from ⟨a, mem_univ a⟩)
  refine ⟨c, ?_⟩
  change cost c = sInf (range cost)
  exact (IsLeast.csInf_eq ⟨mem_range_self c, by
    rintro _ ⟨d, rfl⟩
    exact hc d (mem_univ _)⟩).symm

theorem exists_dense_phase_grid : denseGridStatement := by
  intro δ hδ
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_univ : IsCompact (univ : Set Circle)).finite_cover_balls hδ
  refine ⟨hs.toFinset, fun z => ?_⟩
  obtain ⟨g, hg, hz⟩ := mem_iUnion₂.mp (hcover (mem_univ z))
  exact ⟨g, hs.mem_toFinset.mpr hg, by simpa [dist_comm] using hz⟩

theorem empirical_class_entropy : classEntropyFrequencyStatement := by
  intro n m _ x c
  classical
  have hmap : (tableJoint x c).map Prod.snd = tableLaw c := tableLaw_map _ measurable_snd
  change groupingClassEntropy (tableJoint x c) = _
  rw [groupingClassEntropy_eq_sum _ (Finset.univ.image c)]
  · rw [hmap]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    rw [table_frequency _ _ (measurableSet_singleton _)]
    rfl
  · rw [hmap]
    change (Measure.map c (uniformOn univ)) _ = _
    rw [Measure.map_apply (measurable_of_finite c) (Finset.univ.image c).measurableSet]
    convert (measure_univ (μ := uniformOn (univ : Set (Fin n)))) using 2
    exact eq_univ_of_forall fun i => by simp

private theorem uniform_prod {n m : ℕ} [NeZero n] [NeZero m] :
    (uniformOn (univ : Set (Fin n))).prod (uniformOn (univ : Set (Fin m))) =
      uniformOn (univ : Set (Fin n × Fin m)) := by
  apply Measure.ext_of_singleton
  rintro ⟨i, j⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
  simp [← Finset.coe_univ, ← Finset.coe_singleton, uniformOn_apply_finset, Fintype.card_prod,
    ENNReal.mul_inv]

theorem empirical_pooled_residual : pooledResidualTableStatement := by
  intro n m _ _ x c
  let f : Fin n → CircleWord m × CircleWord m := fun i => (x i, c i)
  let r : (CircleWord m × CircleWord m) × Fin m → Circle :=
    fun p => p.1.1 p.2 * (p.1.2 p.2)⁻¹
  have hf : MeasurePreserving f (uniformOn univ) (tableJoint x c : Measure _) :=
    ⟨measurable_of_finite f, rfl⟩
  have hp := hf.prod (MeasurePreserving.id (uniformOn (univ : Set (Fin m))))
  have ht := (⟨measurable_groupingResidual m, rfl⟩ :
    MeasurePreserving r _ (pooledResidual (tableJoint x c) : Measure Circle)).comp hp
  apply Subtype.ext
  change (pooledResidual (tableJoint x c) : Measure Circle) =
    Measure.map (residualEntries x c) (uniformOn univ)
  rw [← uniform_prod, ← ht.map_eq]
  rfl

private theorem continuous_tableLaw {ι E : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] : Continuous (tableLaw : (ι → E) → ProbabilityMeasure E) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro f
  have h (x : ι → E) : (∫ z, f z ∂(tableLaw x : Measure E)) =
      ∑ i, ((Fintype.card ι : ℝ)⁻¹ * f (x i)) := by
    change (∫ z, f z ∂Measure.map x (uniformOn (univ : Set ι))) = _
    rw [integral_map (measurable_of_finite x).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp [uniformOn_univ, measureReal_def, div_eq_mul_inv]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ => (f.continuous.comp (continuous_apply i)).const_mul _

private theorem continuous_residual_cost {n m : ℕ} [NeZero n] [NeZero m]
    {α : ℝ} (hα : IsArcLength α) (x : Fin n → CircleWord m) :
    Continuous (fun c => arcEntropy α (pooledResidual (tableJoint x c))) := by
  change Continuous (fun c => arcEntropy α (GroupingSpec.pooledResidual (tableJoint x c)))
  have hr (c : Fin n → CircleWord m) := empirical_pooled_residual x c
  simp_rw [hr]
  apply (continuous_arc_entropy α hα).comp (continuous_tableLaw.comp _)
  apply continuous_pi
  intro p
  change Continuous (fun c : Fin n → CircleWord m => x p.1 p.2 * (c p.1 p.2)⁻¹)
  fun_prop

private theorem class_entropy_of_rounding {n m : ℕ} [NeZero n]
    (x c : Fin n → CircleWord m) (q : CircleWord m → CircleWord m)
    (hq : ∀ i j, q (c i) = q (c j) → c i = c j) :
    GroupingSpec.groupingClassEntropy (tableJoint x (q ∘ c)) =
      GroupingSpec.groupingClassEntropy (tableJoint x c) := by
  classical
  rw [empirical_class_entropy, empirical_class_entropy, ← Finset.image_image,
    Finset.sum_image]
  · congr 1
    apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    have he : (fun i => (q ∘ c) i = q (c j)) = (fun i => c i = c j) := by
      funext i
      exact propext ⟨hq i j, congrArg q⟩
    rw [he]
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hq i j huv

theorem empirical_grid_rounding : roundingStatement := by
  intro n m _ _ α hα x c ε hε
  let F := fun d => arcEntropy α (pooledResidual (tableJoint x d))
  have hF : Continuous F := continuous_residual_cost hα x
  have hclose : ∀ᶠ d in 𝓝 c.val, |F d - F c.val| < ε := by
    have h := hF.continuousAt (x := c.val) (Metric.ball_mem_nhds (F c.val) hε)
    filter_upwards [h] with d hd
    simpa [Metric.mem_ball, Real.dist_eq] using hd
  have hdistinct : ∀ᶠ d : Fin n → CircleWord m in 𝓝 c.val,
      ∀ i j, c.val i ≠ c.val j → d i ≠ d j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases h : c.val i = c.val j
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    · have ho : IsOpen {d : Fin n → CircleWord m | d i ≠ d j} :=
        isOpen_ne_fun (continuous_apply i) (continuous_apply j)
      exact (show ∀ᶠ d in 𝓝 c.val, d i ≠ d j from ho.mem_nhds h).mono (fun _ hd _ => hd)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hclose.and hdistinct)
  refine ⟨min ε η, lt_min hε hη, ?_⟩
  intro G hG
  choose q hqG hqdist using hG
  let Q : CircleWord m → CircleWord m := fun w j => q (w j)
  let d : GridAssignment x G :=
    ⟨⟨Q ∘ c.val, fun i j h => congrArg Q (c.property i j h)⟩, fun i j => hqG (c.val i j)⟩
  have hb : dist d.val.val c.val < η := by
    exact (dist_pi_lt_iff hη).2 fun i => (dist_pi_lt_iff hη).2 fun j =>
      (hqdist (c.val i j)).trans_le (min_le_right _ _)
  have hd := hball hb
  have hi : ∀ i j, d.val.val i = d.val.val j → c.val i = c.val j := by
    intro i j h
    by_contra hne
    exact hd.2 i j hne h
  exact ⟨d, fun i j => (hqdist (c.val i j)).trans_le (min_le_left _ _),
    fun i j => ⟨hi i j, congrArg Q⟩, class_entropy_of_rounding x c.val Q hi, hd.1⟩

private theorem table_cost_nonneg {n m : ℕ} [NeZero n] [NeZero m] (α k : ℝ) (hk : 0 ≤ k)
    (x c : Fin n → CircleWord m) : 0 ≤ groupingCost α k (tableJoint x c) := by
  have hclass : 0 ≤ GroupingSpec.groupingClassEntropy (tableJoint x c) := by
    rw [empirical_class_entropy]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro w _
    change 0 ≤ Real.negMulLog (frequency fun i => c i ∈ ({w} : Set (CircleWord m)))
    rw [← table_frequency c _ (measurableSet_singleton w)]
    exact Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one
  have harc : 0 ≤ arcEntropy α (pooledResidual (tableJoint x c)) := by
    apply integral_nonneg
    intro u
    dsimp only [Pi.zero_apply, EntropySpec.binaryEntropy]
    have h0 : 0 ≤ arcProbability α (pooledResidual (tableJoint x c)) u := measureReal_nonneg
    have h1 : arcProbability α (pooledResidual (tableJoint x c)) u ≤ 1 := measureReal_le_one
    exact div_nonneg (add_nonneg (Real.negMulLog_nonneg h0 h1)
      (Real.negMulLog_nonneg (by linarith) (by linarith))) (by positivity)
  change 0 ≤ k * _ + (m : ℝ) * _
  exact add_nonneg (mul_nonneg hk hclass) (mul_nonneg (by positivity) harc)

theorem empirical_grid_approximation : gridApproximationStatement := by
  intro n m _ _ α hα k hk x ε hε
  let W := tableLaw x
  let cost := fun Γ : ProbabilityMeasure (CircleWord m × CircleWord m) => groupingCost α k Γ
  let : Nonempty (WordGrouping m) :=
    ⟨⟨fun _ => 1, measurable_const, by simp⟩⟩
  have hb : BddBelow (range (fun c : WordGrouping m => cost (groupingJointLaw W c))) :=
    ⟨0, by
      rintro _ ⟨c, rfl⟩
      change 0 ≤ cost (groupingJointLaw (tableLaw x) c)
      rw [tableJoint_of_grouping x c]
      exact table_cost_nonneg α k hk x _⟩
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt
    (show (⨅ c : WordGrouping m, cost (groupingJointLaw W c)) < groupingInfimum α k W + ε / 2
      by change groupingInfimum α k W < _; linarith)
  let a : Assignment x := ⟨c.val ∘ x, fun i j h => congrArg c.val h⟩
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  obtain ⟨δ, hδ, hround⟩ := empirical_grid_rounding α hα x a (ε / 2 / m) (by positivity)
  refine ⟨δ, hδ, fun G hG => ?_⟩
  obtain ⟨d, _, _, hdH, hdF⟩ := hround G hG
  let : Nonempty (GridAssignment x G) := ⟨d⟩
  have hgrid : BddBelow (range (fun d : GridAssignment x G => cost (tableJoint x d.val.val))) :=
    ⟨0, by rintro _ ⟨d, rfl⟩; exact table_cost_nonneg α k hk x d.val.val⟩
  constructor
  · apply le_ciInf
    intro b
    obtain ⟨e, he⟩ := assignment_extension b.val
    have hle := ciInf_le hb e
    rw [tableJoint_of_grouping x e, he] at hle
    exact hle
  · refine (ciInf_le hgrid d).trans_lt ?_
    have hc' : cost (tableJoint x a.val) < groupingInfimum α k W + ε / 2 := by
      rw [← tableJoint_of_grouping x c]
      exact hc
    have hlt : (m : ℝ) * (arcEntropy α (pooledResidual (tableJoint x d.val.val)) -
        arcEntropy α (pooledResidual (tableJoint x a.val))) < ε / 2 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hm).mp (abs_lt.mp hdF).2
    change k * GroupingSpec.groupingClassEntropy (tableJoint x a.val) +
      (m : ℝ) * arcEntropy α (pooledResidual (tableJoint x a.val)) < _ at hc'
    change k * GroupingSpec.groupingClassEntropy (tableJoint x d.val.val) +
      (m : ℝ) * arcEntropy α (pooledResidual (tableJoint x d.val.val)) < _
    rw [hdH]
    linarith only [hc', hlt]


open private continuous_circleExp isOpenMap_circleExp circleExp_measurePreserving
  mem_translatedArc_iff measurableSet_translatedArc frontier_translatedArc_subset
  letterEntropyBits_sum from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity

local notation "haar" => (circleHaar : Measure Circle)
local notation "turn" => Ioc turnStart (turnStart + 1)
private def cell (p : ℝ × ℝ) : Set Circle := circleExp '' Ioo p.1 p.2

private theorem circleExp_injOn_turn : InjOn circleExp turn := by
  intro x hx y hy hxy
  have heq (t : ℝ) : circleExp t = AddCircle.toCircle (t : UnitAddCircle) := by
    simp [ProcessSpec.circleExp, AddCircle.toCircle_apply_mk]
  simp_rw [heq] at hxy
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx hy).mp
    (AddCircle.injective_toCircle one_ne_zero hxy)

private theorem finite_endpoint_cuts {ι : Type*} [Finite ι] (α : ℝ) (z : ι → Circle) :
    (endpointCutSet α z).Finite := by
  apply (finite_singleton _ |>.insert _).union
  apply Finite.of_finite_image (f := circleExp)
  · exact (finite_range z |>.union (finite_range _)).subset
      (image_subset_iff.mpr inter_subset_right)
  · exact circleExp_injOn_turn.mono inter_subset_left

private theorem mem_cells {K : Finset ℝ} {p : ℝ × ℝ} :
    p ∈ cells K ↔ p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 < p.2 ∧ ∀ t ∈ K, t ∉ Ioo p.1 p.2 := by
  classical
  simp [cells, and_assoc]

private theorem cuts_bounds {ι : Type*} {α : ℝ} {z : ι → Circle} {K : Finset ℝ}
    (hK : (K : Set ℝ) = endpointCutSet α z) {t : ℝ} (ht : t ∈ K) :
    turnStart ≤ t ∧ t ≤ turnStart + 1 := by
  have h : t ∈ endpointCutSet α z := hK ▸ ht
  rcases h with h | h
  · simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl <;> constructor <;> linarith
  · exact ⟨h.1.1.le, h.1.2⟩

private theorem cell_subset_turn {ι : Type*} {α : ℝ} {z : ι → Circle} {K : Finset ℝ}
    (hK : (K : Set ℝ) = endpointCutSet α z) {p : ℝ × ℝ} (hp : p ∈ cells K) :
    Ioo p.1 p.2 ⊆ turn := by
  have hp := mem_cells.mp hp
  intro t ht
  exact ⟨(cuts_bounds hK hp.1).1.trans_lt ht.1,
    ht.2.le.trans (cuts_bounds hK hp.2.1).2⟩

private theorem cell_interval_disjoint {K : Finset ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ cells K) (hq : q ∈ cells K) (hne : p ≠ q) :
    Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2) := by
  rw [Set.disjoint_left]
  intro t ht hu
  obtain ⟨hp₁, hp₂, _, hp⟩ := mem_cells.mp hp
  obtain ⟨hq₁, hq₂, _, hq⟩ := mem_cells.mp hq
  have hl : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact (hp q.1 hq₁ ⟨h, hu.1.trans ht.2⟩).elim
    · exact h
    · exact (hq p.1 hp₁ ⟨h, ht.1.trans hu.2⟩).elim
  have hr : p.2 = q.2 := by
    rcases lt_trichotomy p.2 q.2 with h | h | h
    · exact (hq p.2 hp₂ ⟨hu.1.trans ht.2, h⟩).elim
    · exact h
    · exact (hp q.2 hq₂ ⟨ht.1.trans hu.2, h⟩).elim
  exact hne (Prod.ext hl hr)

private theorem cell_disjoint {ι : Type*} {α : ℝ} {z : ι → Circle} {K : Finset ℝ}
    (hK : (K : Set ℝ) = endpointCutSet α z) {p q : ℝ × ℝ}
    (hp : p ∈ cells K) (hq : q ∈ cells K) (hne : p ≠ q) :
    Disjoint (cell p) (cell q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
  have := circleExp_injOn_turn (cell_subset_turn hK hq hu) (cell_subset_turn hK hp ht) he
  exact Set.disjoint_left.mp (cell_interval_disjoint hp hq hne) ht (this ▸ hu)

private theorem cell_length {ι : Type*} {α : ℝ} {z : ι → Circle} {K : Finset ℝ}
    (hK : (K : Set ℝ) = endpointCutSet α z) {p : ℝ × ℝ} (hp : p ∈ cells K) :
    haar (cell p) = ENNReal.ofReal (p.2 - p.1) := by
  have ho : IsOpen (cell p) := isOpenMap_circleExp _ isOpen_Ioo
  have hsub := cell_subset_turn hK hp
  have hpre : circleExp ⁻¹' cell p ∩ turn = Ioo p.1 p.2 := by
    ext t
    constructor
    · rintro ⟨⟨u, hu, he⟩, ht⟩
      exact circleExp_injOn_turn (hsub hu) ht he ▸ hu
    · exact fun ht => ⟨⟨t, ht, rfl⟩, hsub ht⟩
  rw [← circleExp_measurePreserving.map_eq, Measure.map_apply continuous_circleExp.measurable
    ho.measurableSet, Measure.restrict_apply (ho.measurableSet.preimage continuous_circleExp.measurable)]
  change volume (circleExp ⁻¹' cell p ∩ turn) = _
  rw [hpre, Real.volume_Ioo]

private theorem exists_cell_of_not_cut {K : Finset ℝ}
    (hL : turnStart ∈ K) (hR : turnStart + 1 ∈ K)
    {t : ℝ} (ht : t ∈ turn) (htK : t ∉ K) : ∃ p ∈ cells K, t ∈ Ioo p.1 p.2 := by
  classical
  let KL := K.filter (· < t)
  let KR := K.filter (t < ·)
  have hKL : KL.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨hL, ht.1⟩⟩
  have hKR : KR.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨hR, lt_of_le_of_ne ht.2
    (fun h => htK (h ▸ hR))⟩⟩
  let l := KL.max' hKL
  let r := KR.min' hKR
  obtain ⟨hlK, hlt⟩ := Finset.mem_filter.mp (KL.max'_mem hKL)
  obtain ⟨hrK, htr⟩ := Finset.mem_filter.mp (KR.min'_mem hKR)
  refine ⟨(l,r), mem_cells.mpr ⟨hlK, hrK, hlt.trans htr, ?_⟩, ⟨hlt,htr⟩⟩
  intro v hv hvI
  rcases lt_trichotomy v t with h | h | h
  · exact (not_lt_of_ge (KL.le_max' v (Finset.mem_filter.mpr ⟨hv,h⟩))) hvI.1
  · exact htK (h ▸ hv)
  · exact (not_lt_of_ge (KR.min'_le v (Finset.mem_filter.mpr ⟨hv,h⟩))) hvI.2

private theorem ae_in_cell {ι : Type*} {α : ℝ} {z : ι → Circle} {K : Finset ℝ}
    (hK : (K : Set ℝ) = endpointCutSet α z) :
    ∀ᵐ u ∂haar, ∃ p ∈ cells K, u ∈ cell p := by
  have hL : turnStart ∈ K := by
    change turnStart ∈ (K : Set ℝ)
    rw [hK]
    exact Or.inl (by simp)
  have hR : turnStart + 1 ∈ K := by
    change turnStart + 1 ∈ (K : Set ℝ)
    rw [hK]
    exact Or.inl (by simp)
  rw [← circleExp_measurePreserving.map_eq,
    ae_map_iff continuous_circleExp.measurable.aemeasurable]
  · change ∀ᵐ t ∂volume.restrict turn, _
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (K.finite_toSet.countable.ae_notMem (volume : Measure ℝ))]
      with t ht hnot
    obtain ⟨p, hp, htp⟩ := exists_cell_of_not_cut hL hR ht hnot
    exact ⟨p, hp, ⟨t, htp, rfl⟩⟩
  · have he : {u | ∃ p ∈ cells K, u ∈ cell p} = ⋃ p ∈ cells K, cell p := by
      ext u
      simp
    rw [he]
    exact Finset.measurableSet_biUnion _ fun _ _ =>
      (isOpenMap_circleExp _ isOpen_Ioo).measurableSet

private theorem hit_constant_on_cell {ι : Type*} {α : ℝ} {z : ι → Circle} {K : Finset ℝ}
    (hK : (K : Set ℝ) = endpointCutSet α z) {p : ℝ × ℝ} (hp : p ∈ cells K)
    (i : ι) {u : Circle} (hu : u ∈ cell p) :
    z i ∈ translatedArc α u ↔ z i ∈ translatedArc α (cellStart p) := by
  let g : ℝ → Circle := fun t => (circleExp t)⁻¹ * z i
  have hg : Continuous g := continuous_circleExp.inv.mul continuous_const
  let A := halfOpenArc α
  have hf : frontier A ⊆ {circleExp 0, circleExp α} := by
    simpa [ArcSpec.translatedArc, A] using frontier_translatedArc_subset (α := α) (1 : Circle)
  have hs : Ioo p.1 p.2 ⊆ (frontier (g ⁻¹' A))ᶜ := by
    intro t ht hfront
    have he := hf (hg.frontier_preimage_subset A hfront)
    have he' : circleExp t ∈ range z ∪ range (fun j => z j * (circleExp α)⁻¹) := by
      have h0 : circleExp 0 = 1 := by simp [ProcessSpec.circleExp]
      simp only [mem_insert_iff, mem_singleton_iff, h0] at he
      rcases he with h | h
      · exact Or.inl ⟨i, by
          have hh := congrArg (fun v : Circle => circleExp t * v) h
          simpa [g] using hh⟩
      · exact Or.inr ⟨i, by
          have hh := congrArg (fun v : Circle => circleExp t * v * (circleExp α)⁻¹) h
          simpa [g, mul_assoc] using hh⟩
    apply (mem_cells.mp hp).2.2.2 t _ ht
    change t ∈ (K : Set ℝ)
    rw [hK]
    exact Or.inr ⟨cell_subset_turn hK hp ht, he'⟩
  rw [compl_frontier_eq_union_interior] at hs
  have hd : Disjoint (interior (g ⁻¹' A)) (interior (g ⁻¹' A)ᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have hcases := isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hd hs
  obtain ⟨t, ht, rfl⟩ := hu
  have hm : (p.1 + p.2) / 2 ∈ Ioo p.1 p.2 := by
    have h := (mem_cells.mp hp).2.2.1
    exact ⟨by linarith, by linarith⟩
  rw [mem_translatedArc_iff, mem_translatedArc_iff]
  change t ∈ g ⁻¹' A ↔ (p.1 + p.2) / 2 ∈ g ⁻¹' A
  rcases hcases with h | h
  · exact iff_of_true (interior_subset (h ht)) (interior_subset (h hm))
  · exact iff_of_false (interior_subset (h ht)) (interior_subset (h hm))

private theorem integral_eq_finset_cells {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : Finset ι) (U : ι → Set X)
    (f : X → ℝ) (v : ι → ℝ)
    (hm : ∀ i ∈ s, MeasurableSet (U i))
    (hd : Set.Pairwise (s : Set ι) (fun i j => Disjoint (U i) (U j)))
    (hae : ∀ᵐ x ∂μ, ∃ i ∈ s, x ∈ U i)
    (hc : ∀ i ∈ s, ∀ x ∈ U i, f x = v i) :
    (∫ x, f x ∂μ) = ∑ i ∈ s, μ.real (U i) * v i := by
  have hres : ∀ i ∈ s, f =ᵐ[μ.restrict (U i)] fun _ => v i :=
    fun i hi => (ae_restrict_mem (hm i hi)).mono (hc i hi)
  have hu : μ.restrict (⋃ i ∈ s, U i) = μ :=
    Measure.restrict_eq_self_of_ae_mem (hae.mono fun x ⟨i, hi, hx⟩ => mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  calc
    (∫ x, f x ∂μ) = ∫ x in ⋃ i ∈ s, U i, f x ∂μ := by rw [hu]
    _ = ∑ i ∈ s, ∫ x in U i, f x ∂μ :=
      integral_biUnion_finset s hm hd fun i hi => (integrable_const _).congr (hres i hi).symm
    _ = _ := Finset.sum_congr rfl fun i hi => by
      rw [integral_congr_ae (hres i hi), setIntegral_const, smul_eq_mul]

theorem empirical_arc_entropy_cells : arcEntropyCellsStatement := by
  intro ι _ _ _ _ α hα z
  let K := (finite_endpoint_cuts α z).toFinset
  have hK : (K : Set ℝ) = endpointCutSet α z := Finite.coe_toFinset _
  have hprob (u : Circle) : arcProbability α (tableLaw z) u =
      frequency (fun i => z i ∈ translatedArc α u) :=
    table_frequency z _ (measurableSet_translatedArc hα u)
  refine ⟨K, hK, ?_⟩
  change (∫ u, binaryEntropy (arcProbability α (tableLaw z) u) ∂haar) = _
  simp_rw [hprob]
  rw [integral_eq_finset_cells haar (cells K) cell _
    (fun p => binaryEntropy (frequency (fun i => z i ∈ translatedArc α (cellStart p))))
    (fun _ _ => (isOpenMap_circleExp _ isOpen_Ioo).measurableSet)
    (fun _ hp _ hq hne => cell_disjoint hK hp hq hne) (ae_in_cell hK)]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [measureReal_def, cell_length hK hp, ENNReal.toReal_ofReal (sub_nonneg.mpr
      (mem_cells.mp hp).2.2.1.le)]
  · intro p hp u hu
    congr 2
    funext i
    exact propext (hit_constant_on_cell hK hp i hu)

theorem empirical_residual_entropy_cells : residualEntropyCellsStatement := by
  intro n m _ _ α hα x c
  rw [empirical_pooled_residual x c]
  exact empirical_arc_entropy_cells α hα (residualEntries x c)

private theorem table_arc_word_integrand {n m : ℕ} [NeZero n] {α : ℝ} (hα : IsArcLength α)
    (x : Fin n → CircleWord m) (u : CircleWord m) :
    letterEntropyBits (tableLaw x : Measure (CircleWord m)) (arcWordBits α u) =
      tableArcWordEntropy α x u := by
  change EntropySpec.letterEntropyBits (tableLaw x : Measure (CircleWord m)) (arcWordBits α u) = _
  rw [letterEntropyBits_sum]
  unfold tableArcWordEntropy
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  have hm : Measurable (arcWordBits α u) :=
    (measurable_arc_word_bits α hα m).comp (measurable_const.prodMk measurable_id)
  rw [table_frequency x _ (hm (measurableSet_singleton b))]
  rfl

theorem empirical_arc_word_entropy_cells : arcWordEntropyCellsStatement := by
  intro n m _ α hα x
  classical
  let K (j : Fin m) := (finite_endpoint_cuts α (fun i => x i j)).toFinset
  have hK (j : Fin m) : (K j : Set ℝ) = endpointCutSet α (fun i => x i j) :=
    Finite.coe_toFinset _
  let P := ∀ j : Fin m, ↥(cells (K j))
  let box (p : P) := (univ : Set (Fin m)).pi fun j => cell (p j).val
  let v (p : P) := tableArcWordEntropy α x (fun j => cellStart (p j).val)
  have hm (p : P) : MeasurableSet (box p) :=
    MeasurableSet.univ_pi fun _ => (isOpenMap_circleExp _ isOpen_Ioo).measurableSet
  have hd : Pairwise fun p q : P => Disjoint (box p) (box q) := by
    intro p q hpq
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ q j := by
      by_contra! h
      exact hpq (funext h)
    have hj' : (p j).val ≠ (q j).val := fun h => hj (Subtype.ext h)
    rw [Set.disjoint_left]
    intro u hu hv
    exact Set.disjoint_left.mp (cell_disjoint (hK j) (p j).property (q j).property hj')
      (hu j (mem_univ j)) (hv j (mem_univ j))
  have hae : ∀ᵐ u ∂arcWordHaar m, ∃ p : P, u ∈ box p := by
    have hall : ∀ᵐ u ∂arcWordHaar m, ∀ j, ∃ p ∈ cells (K j), u j ∈ cell p :=
      Filter.eventually_all.mpr fun j =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => haar) (i := j)).eventually (ae_in_cell (hK j))
    filter_upwards [hall] with u hu
    choose p hp hu using hu
    exact ⟨fun j => ⟨p j, hp j⟩, fun j _ => hu j⟩
  have hc (p : P) (u : CircleWord m) (hu : u ∈ box p) :
      tableArcWordEntropy α x u = v p := by
    have hbits (i : Fin n) :
        arcWordBits α u (x i) = arcWordBits α (fun j => cellStart (p j).val) (x i) := by
      funext j
      simp only [ArcSpec.arcWordBits, decide_eq_decide]
      exact hit_constant_on_cell (hK j) (p j).property i (hu j (mem_univ j))
    unfold tableArcWordEntropy v
    simp_rw [hbits]
    rfl
  have hweight (p : P) : (arcWordHaar m).real (box p) =
      ∏ j, ((p j).val.2 - (p j).val.1) := by
    rw [measureReal_def]
    change (Measure.pi (fun _ : Fin m => haar) (univ.pi fun j => cell (p j).val)).toReal = _
    rw [Measure.pi_pi, ENNReal.toReal_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [cell_length (hK j) (p j).property, ENNReal.toReal_ofReal
      (sub_nonneg.mpr (mem_cells.mp (p j).property).2.2.1.le)]
  refine ⟨K, hK, ?_⟩
  change (∫ u, letterEntropyBits (tableLaw x : Measure (CircleWord m)) (arcWordBits α u)
    ∂arcWordHaar m) = _
  simp_rw [table_arc_word_integrand hα x]
  let : IsProbabilityMeasure (arcWordHaar m) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => haar)))
  rw [integral_eq_finset_cells (arcWordHaar m) Finset.univ box _ v
    (fun p _ => hm p) (fun _ _ _ _ hne => hd hne)
    (hae.mono fun u ⟨p, hp⟩ => ⟨p, Finset.mem_univ _, hp⟩) (fun p _ u => hc p u)]
  simp_rw [hweight]
  rfl

end
end ShiftLimits
