import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.Arc
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcContinuity
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Perfect
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

local notation "haar" => (circleHaar : Measure Circle)

private instance haar_isHaar : Measure.IsHaarMeasure haar := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private theorem continuous_circleExp : Continuous circleExp :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

private theorem isOpenMap_circleExp : IsOpenMap circleExp :=
  isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap

private theorem measurableSet_halfOpenArc {α : ℝ} (hα : 0 < α) :
    MeasurableSet (halfOpenArc α) := by
  have hs : Ico (0 : ℝ) α = Ioo 0 α ∪ {0} := by
    ext x
    simp only [mem_Ico, mem_union, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxa⟩
      rcases hx.eq_or_lt with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl ⟨hx, hxa⟩
    · rintro (⟨hx, hxa⟩ | rfl)
      · exact ⟨hx.le, hxa⟩
      · exact ⟨le_rfl, hα⟩
  change MeasurableSet (circleExp '' (Ico 0 α))
  rw [hs, image_union, image_singleton]
  exact (isOpenMap_circleExp _ isOpen_Ioo).measurableSet.union (measurableSet_singleton _)

private theorem mem_translatedArc_iff {α : ℝ} {u z : Circle} :
    z ∈ translatedArc α u ↔ u⁻¹ * z ∈ halfOpenArc α := by
  change (∃ x ∈ halfOpenArc α, u * x = z) ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨u⁻¹ * z, h, by simp⟩

theorem measurable_arc_hit : ArcContinuitySpec.measurableArcHit := by
  intro α hα
  simp_rw [mem_translatedArc_iff]
  exact (measurableSet_halfOpenArc hα.2.1).preimage (measurable_fst.inv.mul measurable_snd)

private theorem measurableSet_translatedArc {α : ℝ} (hα : IsArcLength α) (u : Circle) :
    MeasurableSet (translatedArc α u) :=
  (measurable_arc_hit α hα).preimage (measurable_const.prodMk measurable_id)

theorem measurable_arc_word_bits : ArcContinuitySpec.measurableArcWordBits := by
  intro α hα m
  refine measurable_pi_iff.mpr fun i => ?_
  apply measurable_to_bool
  have hcoord : Measurable (fun p : (Fin m → Circle) × (Fin m → Circle) =>
      (p.1 i, p.2 i)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  convert (measurable_arc_hit α hα).preimage hcoord using 1
  ext p
  simp [ArcSpec.arcWordBits]

private theorem measurable_section_mass {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {s : Set (A × B)} (hs : MeasurableSet s) :
    Measurable (fun p : A × ProbabilityMeasure B => (p.2 : Measure B).real (Prod.mk p.1 ⁻¹' s)) := by
  let κ : Kernel (A × ProbabilityMeasure B) B :=
    ⟨fun p => (p.2 : Measure B), measurable_subtype_coe.comp measurable_snd⟩
  let : IsMarkovKernel κ := ⟨fun p => p.2.property⟩
  have hs' : MeasurableSet {q : (A × ProbabilityMeasure B) × B | (q.1.1, q.2) ∈ s} :=
    hs.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ) hs').ennreal_toReal

theorem measurable_arc_probability : ArcContinuitySpec.measurableArcProbability := by
  intro α hα
  exact measurable_section_mass (measurable_arc_hit α hα)

theorem measurable_arc_word_probability : ArcContinuitySpec.measurableArcWordProbability := by
  intro α hα m b
  exact measurable_section_mass ((measurable_arc_word_bits α hα m) (measurableSet_singleton b))

private theorem continuous_binaryEntropy : Continuous EntropySpec.binaryEntropy := by
  unfold EntropySpec.binaryEntropy
  exact (Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _

theorem measurable_arc_entropy_integrand : ArcContinuitySpec.measurableArcEntropyIntegrand := by
  intro α hα
  exact continuous_binaryEntropy.measurable.comp (measurable_arc_probability α hα)

open OrdinaryV89.ApEntropyDefsSpec in
private theorem letterEntropyBits_sum {B D : Type*} [MeasurableSpace B] [Fintype D]
    (μ : ProbabilityMeasure B) (f : B → D) :
    EntropySpec.letterEntropyBits (μ : Measure B) f =
      (∑ b : D, Real.negMulLog ((μ : Measure B).real (f ⁻¹' {b}))) / Real.log 2 := by
  unfold EntropySpec.letterEntropyBits letterEntropyReal letterEntropy entropy letterLaw
  rw [tsum_fintype, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ENNReal.toReal_ofReal ?_
  exact Real.negMulLog_nonneg (by positivity) measureReal_le_one

theorem measurable_arc_word_entropy_integrand :
    ArcContinuitySpec.measurableArcWordEntropyIntegrand := by
  intro α hα m
  simp_rw [letterEntropyBits_sum]
  exact (Finset.measurable_fun_sum _ fun b _ =>
    Real.continuous_negMulLog.measurable.comp (measurable_arc_word_probability α hα m b)).div_const _

private theorem frontier_translatedArc_subset {α : ℝ} (u : Circle) :
    frontier (translatedArc α u) ⊆ {u * circleExp 0, u * circleExp α} := by
  let f : ℝ → Circle := fun t => u * circleExp t
  have hf : Continuous f := continuous_const.mul continuous_circleExp
  have ho : IsOpenMap f := (Homeomorph.mulLeft u).isOpenMap.comp isOpenMap_circleExp
  have heq : translatedArc α u = f '' Ico 0 α := by
    change _ '' (circleExp '' (Ico 0 α)) = _
    rw [image_image]
  have hclosed : closure (translatedArc α u) ⊆ f '' Icc 0 α :=
    closure_minimal (heq ▸ image_mono Ico_subset_Icc_self) (isCompact_Icc.image hf).isClosed
  have hopen : f '' Ioo 0 α ⊆ interior (translatedArc α u) :=
    interior_maximal (heq ▸ image_mono Ioo_subset_Ico_self) (ho _ isOpen_Ioo)
  rintro z ⟨hz, hn⟩
  obtain ⟨t, ht, rfl⟩ := hclosed hz
  have hti : t ∉ Ioo 0 α := fun hi => hn (hopen (mem_image_of_mem f hi))
  simp only [mem_Ioo, not_and_or, not_lt] at hti
  rcases hti with h | h
  · have : t = 0 := le_antisymm h ht.1
    simp [this, f]
  · have : t = α := le_antisymm ht.2 h
    simp [this, f]

private instance circle_perfect : PerfectSpace Circle := by
  let : Nontrivial Circle := ⟨⟨1, -1, by
    intro h
    have hz := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at hz⟩⟩
  infer_instance

private theorem ae_no_endpoint (μ : Measure Circle) [IsFiniteMeasure μ] (c : Circle) :
    ∀ᵐ u ∂haar, μ {u * c} = 0 := by
  have hs : MeasurableSet {p : Circle × Circle | p.2 ≠ p.1 * c} :=
    (measurableSet_eq_fun measurable_snd (measurable_fst.mul measurable_const)).compl
  have h := (Measure.ae_ae_comm (μ := haar) (ν := μ) hs).2
    (Eventually.of_forall fun z => show ∀ᵐ u ∂haar, z ≠ u * c from by
      rw [ae_iff]
      have heq : {u : Circle | ¬ z ≠ u * c} = {z * c⁻¹} := by
        ext u
        simp only [mem_ofPred_eq, not_not, mem_singleton_iff]
        constructor
        · rintro rfl
          simp
        · rintro rfl
          simp
      rw [heq, measure_singleton])
  filter_upwards [h] with u hu
  rw [ae_iff] at hu
  simpa only [not_not, ofPred_eq_eq_singleton] using hu

theorem ae_arc_frontier_null : ArcContinuitySpec.aeArcFrontierNull := by
  intro α _ μ
  filter_upwards [ae_no_endpoint (μ : Measure Circle) (circleExp 0),
    ae_no_endpoint (μ : Measure Circle) (circleExp α)] with u h0 hα
  exact measure_mono_null (frontier_translatedArc_subset u) (measure_union_null h0 hα)

private theorem frontier_iInter_subset_union {ι X : Type*} [Finite ι] [TopologicalSpace X]
    (s : ι → Set X) : frontier (⋂ i, s i) ⊆ ⋃ i, frontier (s i) := by
  intro x hx
  have hclosed (i : ι) : x ∈ closure (s i) := closure_mono (iInter_subset s i) hx.1
  have hn : x ∉ ⋂ i, interior (s i) := by
    rw [← interior_iInter_of_finite]
    exact hx.2
  obtain ⟨i, hi⟩ := not_forall.mp (fun h => hn (mem_iInter.mpr h))
  exact mem_iUnion.mpr ⟨i, hclosed i, hi⟩

private theorem arcWordBits_fiber {m : ℕ} (α : ℝ) (u : Fin m → Circle) (b : Fin m → Bool) :
    arcWordBits α u ⁻¹' {b} =
      ⋂ i : Fin m, (fun w : Fin m → Circle => w i) ⁻¹'
        (if b i then translatedArc α (u i) else (translatedArc α (u i))ᶜ) := by
  ext w
  simp only [mem_preimage, mem_singleton_iff, funext_iff, mem_iInter, arcWordBits,
    ArcSpec.arcWordBits]
  apply forall_congr'
  intro i
  cases b i <;> simp

private theorem frontier_arcWordBits_subset {m : ℕ} (α : ℝ) (u : Fin m → Circle)
    (b : Fin m → Bool) :
    frontier (arcWordBits α u ⁻¹' {b}) ⊆
      ⋃ i : Fin m, (fun w : Fin m → Circle => w i) ⁻¹' frontier (translatedArc α (u i)) := by
  rw [arcWordBits_fiber]
  refine (frontier_iInter_subset_union _).trans (iUnion_mono fun i => ?_)
  refine ((continuous_apply i).frontier_preimage_subset _).trans ?_
  cases b i <;> simp [frontier_compl]

private theorem ae_arcWord_frontier_null {α : ℝ} (hα : IsArcLength α) {m : ℕ}
    (μ : ProbabilityMeasure (Fin m → Circle)) :
    ∀ᵐ u ∂arcWordHaar m, ∀ b : Fin m → Bool,
      (μ : Measure (Fin m → Circle)) (frontier (arcWordBits α u ⁻¹' {b})) = 0 := by
  have h (i : Fin m) : ∀ᵐ u ∂arcWordHaar m,
      (μ : Measure (Fin m → Circle)) ((fun w => w i) ⁻¹' frontier (translatedArc α (u i))) = 0 := by
    have hm : Measurable (fun w : Fin m → Circle => w i) := measurable_pi_apply i
    have hmap := ae_arc_frontier_null α hα (μ.map (fun w => w i))
    have hp : MeasurePreserving (fun u : Fin m → Circle => u i) (arcWordHaar m) haar :=
      measurePreserving_eval (fun _ : Fin m => haar) i
    filter_upwards [hp.quasiMeasurePreserving.ae hmap] with u hu
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm
      isClosed_frontier.measurableSet] using hu
  filter_upwards [ae_all_iff.mpr h] with u hu b
  exact measure_mono_null (frontier_arcWordBits_subset α u b) (measure_iUnion_null hu)

theorem ae_arc_word_frontier_null : ArcContinuitySpec.aeArcWordFrontierNull := by
  intro α hα m ι _ μ
  exact ae_all_iff.mpr fun i => ae_arcWord_frontier_null hα (μ i)

private theorem measurable_arcProbability_fixed {α : ℝ} (hα : IsArcLength α)
    (μ : ProbabilityMeasure Circle) : Measurable (arcProbability α μ) :=
  (measurable_arc_probability α hα).comp (measurable_id.prodMk measurable_const)

private theorem arcProbability_mem_Icc (α : ℝ) (μ : ProbabilityMeasure Circle) (u : Circle) :
    arcProbability α μ u ∈ Icc (0 : ℝ) 1 :=
  ⟨by exact ENNReal.toReal_nonneg, measureReal_le_one⟩

private theorem tendsto_measureReal {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {μ : ProbabilityMeasure X}
    {μs : ℕ → ProbabilityMeasure X} (ht : Tendsto μs atTop (𝓝 μ))
    {s : Set X} (hs : (μ : Measure X) (frontier s) = 0) :
    Tendsto (fun n => (μs n : Measure X).real s) atTop (𝓝 ((μ : Measure X).real s)) :=
  (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) s)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht hs)

private theorem ae_tendsto_arcProbability {α : ℝ} (hα : IsArcLength α)
    {μ : ProbabilityMeasure Circle} {μs : ℕ → ProbabilityMeasure Circle}
    (ht : Tendsto μs atTop (𝓝 μ)) :
    ∀ᵐ u ∂haar, Tendsto (fun n => arcProbability α (μs n) u) atTop
      (𝓝 (arcProbability α μ u)) :=
  (ae_arc_frontier_null α hα μ).mono fun _ hu => tendsto_measureReal ht hu

private theorem exists_negMulLog_bound :
    ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖Real.negMulLog x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    Real.continuous_negMulLog.norm.continuousOn (K := Icc (0 : ℝ) 1)
  exact ⟨C, fun x hx => hC (mem_image_of_mem _ hx)⟩

theorem continuous_arc_word_entropy : ArcContinuitySpec.continuousArcWordEntropy := by
  intro α hα m
  apply continuous_iff_seqContinuous.mpr
  intro μs μ ht
  obtain ⟨C, hC⟩ := exists_negMulLog_bound
  change Tendsto (fun n => ∫ u, _ ∂arcWordHaar m) atTop (𝓝 (∫ u, _ ∂arcWordHaar m))
  let : IsProbabilityMeasure (arcWordHaar m) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin m => haar))
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (Fintype.card (Fin m → Bool) : ℝ) * C / Real.log 2) ?_
    (integrable_const _) ?_ ?_
  · intro n
    exact ((measurable_arc_word_entropy_integrand α hα m).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun u => by
      rw [letterEntropyBits_sum, norm_div, Real.norm_eq_abs (Real.log 2),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
      refine (norm_sum_le _ _).trans ?_
      exact (Finset.sum_le_sum fun _ _ => hC _ ⟨ENNReal.toReal_nonneg, measureReal_le_one⟩).trans_eq
        (by simp)
  · filter_upwards [ae_arcWord_frontier_null hα μ] with u hu
    simp_rw [letterEntropyBits_sum]
    exact (tendsto_finsetSum _ fun b _ =>
      (Real.continuous_negMulLog.tendsto _).comp (tendsto_measureReal ht (hu b))).div_const _

theorem arc_probability_memLp : ArcContinuitySpec.arcProbabilityMemLp := by
  intro α hα μ
  apply MemLp.of_bound (measurable_arcProbability_fixed hα μ).aestronglyMeasurable 1
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (arcProbability_mem_Icc α μ u).1]
    exact (arcProbability_mem_Icc α μ u).2

theorem continuous_arc_probability_l2 : ArcContinuitySpec.continuousArcProbabilityL2 := by
  intro α hα μ
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro μs ht
  have hd : Tendsto (fun n => ∫ u, (arcProbability α (μs n) u - arcProbability α μ u) ^ 2 ∂haar)
      atTop (𝓝 (∫ _ : Circle, (0 : ℝ) ∂haar)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (((measurable_arcProbability_fixed hα (μs n)).sub
        (measurable_arcProbability_fixed hα μ)).pow_const 2).aestronglyMeasurable
    · intro n
      exact Eventually.of_forall fun u => by
        have hx := arcProbability_mem_Icc α (μs n) u
        have hy := arcProbability_mem_Icc α μ u
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have ha : |arcProbability α (μs n) u - arcProbability α μ u| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        simpa using (sq_le_sq.mpr (by simpa using ha) :
          (arcProbability α (μs n) u - arcProbability α μ u) ^ 2 ≤ (1 : ℝ) ^ 2)
    · filter_upwards [ae_tendsto_arcProbability hα ht] with u hu
      simpa using (hu.sub (tendsto_const_nhds (x := arcProbability α μ u))).pow 2
  simpa [ArcSpec.arcDistance, Function.comp_def] using
    (Real.continuous_sqrt.tendsto (∫ _ : Circle, (0 : ℝ) ∂haar)).comp hd

/-- Continuity in the norm topology of Haar L². -/
theorem continuous_arc_probability_toLp (α : ℝ) (hα : IsArcLength α) :
    Continuous (fun μ : ProbabilityMeasure Circle =>
      (arc_probability_memLp α hα μ).toLp (arcProbability α μ)) := by
  have hdist (μ ν : ProbabilityMeasure Circle) :
      dist ((arc_probability_memLp α hα μ).toLp (arcProbability α μ))
        ((arc_probability_memLp α hα ν).toLp (arcProbability α ν)) = arcDistance α μ ν := by
    let f := arcProbability α μ
    let g := arcProbability α ν
    have hf : MemLp f 2 haar := arc_probability_memLp α hα μ
    have hg : MemLp g 2 haar := arc_probability_memLp α hα ν
    change dist (hf.toLp f) (hg.toLp g) = _
    rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
      (hf.sub hg).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    have hn : (∫ x, (f x - g x) ^ 2 ∂haar) ≥ 0 :=
      integral_nonneg fun _ => sq_nonneg _
    simp only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)]
    change _ = Real.sqrt (∫ x, (f x - g x) ^ 2 ∂haar)
    rw [Real.sqrt_eq_rpow, one_div]
  apply continuous_iff_continuousAt.mpr
  intro μ
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [hdist] using (continuous_arc_probability_l2 α hα μ)

theorem continuous_arc_entropy : ArcContinuitySpec.continuousArcEntropy := by
  intro α hα
  apply continuous_iff_seqContinuous.mpr
  intro μs μ ht
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (K := Icc (0 : ℝ) 1)
    continuous_binaryEntropy.norm.continuousOn
  change Tendsto (fun n => ∫ u, _ ∂haar) atTop (𝓝 (∫ u, _ ∂haar))
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact ((measurable_arc_entropy_integrand α hα).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · intro n
    exact Eventually.of_forall fun u => hC (mem_image_of_mem _ (arcProbability_mem_Icc α (μs n) u))
  · filter_upwards [ae_tendsto_arcProbability hα ht] with u h
    exact (continuous_binaryEntropy.tendsto _).comp h

theorem arc_word_entropy_one : ArcContinuitySpec.arcWordEntropyOne := by
  classical
  intro α hα μ
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Circle)
  let ν := μ.map (fun w => w 0)
  have hp : MeasurePreserving e (arcWordHaar 1) haar :=
    measurePreserving_piUnique (fun _ : Fin 1 => haar)
  have heq (u : Fin 1 → Circle) :
      EntropySpec.letterEntropyBits (μ : Measure (Fin 1 → Circle)) (arcWordBits α u) =
        EntropySpec.binaryEntropy (arcProbability α ν (e u)) := by
    let b := Equiv.funUnique (Fin 1) Bool
    let f := fun c : Fin 1 → Bool =>
      Real.negMulLog ((μ : Measure (Fin 1 → Circle)).real (arcWordBits α u ⁻¹' {c}))
    have hsum := b.symm.sum_comp f
    rw [letterEntropyBits_sum]
    change (∑ c, f c) / _ = _
    rw [← hsum]
    have hmap : ∀ (s : Set Circle), MeasurableSet s →
        (μ : Measure (Fin 1 → Circle)).real ((fun w => w 0) ⁻¹' s) = (ν : Measure Circle).real s := by
      intro s hs
      exact congrArg ENNReal.toReal (μ.map_apply' (f := fun w => w 0)
        (measurable_pi_apply (0 : Fin 1)).aemeasurable hs).symm
    have htrue : arcWordBits α u ⁻¹' {b.symm true} =
        (fun w : Fin 1 → Circle => w 0) ⁻¹' translatedArc α (e u) := by
      ext w
      change (arcWordBits α u w = _) ↔ _
      rw [funext_iff, Fin.forall_fin_one]
      change (decide (w 0 ∈ translatedArc α (u 0)) = true) ↔
        w 0 ∈ translatedArc α (u 0)
      simp
    have hfalse : arcWordBits α u ⁻¹' {b.symm false} =
        (fun w : Fin 1 → Circle => w 0) ⁻¹' (translatedArc α (e u))ᶜ := by
      ext w
      change (arcWordBits α u w = _) ↔ _
      rw [funext_iff, Fin.forall_fin_one]
      change (decide (w 0 ∈ translatedArc α (u 0)) = false) ↔
        w 0 ∉ translatedArc α (u 0)
      simp
    have hs := measurableSet_translatedArc hα (e u)
    rw [Fintype.sum_bool]
    dsimp only [f, Function.comp_apply]
    rw [htrue, hfalse, hmap _ hs, hmap _ hs.compl, measureReal_compl hs, probReal_univ]
    simp [ArcSpec.arcProbability, EntropySpec.binaryEntropy]
  change (∫ u, _ ∂arcWordHaar 1) = _
  simp_rw [heq]
  exact hp.integral_comp' (fun x => EntropySpec.binaryEntropy (arcProbability α ν x))

theorem arc_entropy_rotate : ArcContinuitySpec.arcEntropyRotate := by
  intro α hα v μ
  let e := MeasurableEquiv.mulLeft v⁻¹
  have hp : MeasurePreserving e haar haar := measurePreserving_mul_left haar v⁻¹
  have heq (u : Circle) : arcProbability α (rotateLaw v μ) u = arcProbability α μ (e u) := by
    have hs := measurableSet_translatedArc hα u
    have hmap : (rotateLaw v μ : Measure Circle) (translatedArc α u) =
        (μ : Measure Circle) ((fun z => v * z) ⁻¹' translatedArc α u) :=
      μ.map_apply' (measurable_const.mul measurable_id).aemeasurable hs
    change ((rotateLaw v μ : Measure Circle) (translatedArc α u)).toReal = _
    rw [hmap]
    congr 2
    ext z
    change v * z ∈ translatedArc α u ↔ z ∈ translatedArc α (v⁻¹ * u)
    simp only [mem_translatedArc_iff, mul_inv_rev, inv_inv, mul_assoc]
  change (∫ u, EntropySpec.binaryEntropy (arcProbability α (rotateLaw v μ) u) ∂haar) = _
  simp_rw [heq]
  exact hp.integral_comp' (fun x => EntropySpec.binaryEntropy (arcProbability α μ x))

private theorem circleExp_measurePreserving :
    MeasurePreserving circleExp (volume.restrict (Ioc (-1 / 4) (-1 / 4 + 1))) haar := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let vol : Measure UnitAddCircle := volume
  have headd (a b : UnitAddCircle) : e (a + b) = e a * e b := by
    simp only [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  have hv : IsProbabilityMeasure vol := ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (Measure.map e vol) :=
    Measure.isProbabilityMeasure_map_iff e.continuous.measurable.aemeasurable |>.2 hv
  have hInv : (Measure.map e vol).IsMulLeftInvariant := by
    constructor
    intro v
    obtain ⟨a, rfl⟩ := e.surjective v
    have hadd : Measure.map (fun x => a + x) vol = vol :=
      (measurePreserving_add_left vol a).map_eq
    have hmul : Measurable (fun x : Circle => e a * x) := measurable_const.mul measurable_id
    have hplus : Measurable (fun x : UnitAddCircle => a + x) := measurable_const.add measurable_id
    rw [Measure.map_map hmul e.continuous.measurable]
    simp_rw [Function.comp_def, ← headd]
    change Measure.map (e ∘ (fun x : UnitAddCircle => a + x)) vol = _
    rw [← Measure.map_map e.continuous.measurable hplus, hadd]
  have hHaar : (Measure.map e vol).IsHaarMeasure :=
    { toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective }
  have hm : MeasurePreserving e vol haar :=
    ⟨e.continuous.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  convert hm.comp (UnitAddCircle.measurePreserving_mk (-1 / 4)) using 1
  ext t : 1
  simp [e, ProcessSpec.circleExp, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]

private theorem haar_halfOpenArc {α : ℝ} (hα : IsArcLength α) :
    (haar).real (halfOpenArc α) = α := by
  let D : Set ℝ := Ioc (-1 / 4) (-1 / 4 + 1)
  have hsub : Ico (0 : ℝ) α ⊆ D := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, hα.2.2]⟩
  have hinj : InjOn circleExp D := by
    intro x hx y hy hxy
    have heq (t : ℝ) : circleExp t = AddCircle.toCircle (t : UnitAddCircle) := by
      simp [ProcessSpec.circleExp, AddCircle.toCircle_apply_mk]
    simp_rw [heq] at hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx hy).mp
      (AddCircle.injective_toCircle one_ne_zero hxy)
  have hpre : circleExp ⁻¹' halfOpenArc α ∩ D = Ico 0 α := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      exact hinj (hsub hy) hx hyx ▸ hy
    · intro hx
      exact ⟨mem_image_of_mem _ hx, hsub hx⟩
  change (haar (halfOpenArc α)).toReal = α
  rw [← circleExp_measurePreserving.map_eq, Measure.map_apply continuous_circleExp.measurable
    (measurableSet_halfOpenArc hα.2.1), Measure.restrict_apply
      ((measurableSet_halfOpenArc hα.2.1).preimage continuous_circleExp.measurable)]
  change (volume (circleExp ⁻¹' halfOpenArc α ∩ D)).toReal = α
  rw [hpre, Real.volume_Ico]
  simp [ENNReal.toReal_ofReal hα.2.1.le]

theorem integral_arc_probability : ArcContinuitySpec.integralArcProbability := by
  intro α hα μ
  let s : Set (Circle × Circle) := {p | p.2 ∈ translatedArc α p.1}
  have hs : MeasurableSet s := measurable_arc_hit α hα
  let f : Circle → Circle → ℝ := fun u z => s.indicator 1 (u, z)
  have hif : Integrable (Function.uncurry f) ((haar).prod (μ : Measure Circle)) := by
    exact (integrable_const (1 : ℝ)).indicator hs
  have hu (u : Circle) :
      (∫ z, f u z ∂(μ : Measure Circle)) = arcProbability α μ u := by
    have heq : f u = (translatedArc α u).indicator (1 : Circle → ℝ) := by
      funext z
      rfl
    rw [heq, integral_indicator_one (measurableSet_translatedArc hα u)]
    rfl
  have hz (z : Circle) : (∫ u, f u z ∂haar) = α := by
    let e := MeasurableEquiv.divLeft z
    have hp : MeasurePreserving e haar haar := Measure.measurePreserving_div_left haar z
    have heq : (fun u => f u z) =
        fun u => (halfOpenArc α).indicator (1 : Circle → ℝ) (e u) := by
      funext u
      have hk : (u, z) ∈ s ↔ e u ∈ halfOpenArc α := by
        change z ∈ translatedArc α u ↔ z / u ∈ halfOpenArc α
        rw [mem_translatedArc_iff, div_eq_mul_inv, mul_comm z]
      change s.indicator (1 : Circle × Circle → ℝ) (u, z) =
        (halfOpenArc α).indicator (1 : Circle → ℝ) (e u)
      by_cases h : (u, z) ∈ s
      · rw [indicator_of_mem h, indicator_of_mem (hk.mp h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hk.mpr h)]
    rw [heq, hp.integral_comp', integral_indicator_one (measurableSet_halfOpenArc hα.2.1)]
    exact haar_halfOpenArc hα
  simp_rw [← hu, integral_integral_swap hif, hz]
  simp

end

end ShiftLimits
