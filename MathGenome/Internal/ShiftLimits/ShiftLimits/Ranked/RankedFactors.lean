import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.RankedFactors
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.TruncatedLists
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.PrimeListTail
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.ListTails
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Order.Archimedean

import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.TruncatedLists
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology BoundedContinuousFunction BigOperators ENNReal NNReal

namespace ShiftLimits.Ranked.RankedFactors

open ListsSpec MarksSpec PrimeListTailSpec RankedFactorsSpec
open ProcessSpec (Path uniformPrefix finiteProjection shiftedRow finiteMarginal iid)

noncomputable section

private instance : SeparableSpace LengthSequence := by
  classical
  let approx (s : Finset ℕ) (q : s → ℚ) : LengthSequence :=
    ∑ i : s, lp.single 1 (i : ℕ) (q i : ℝ)
  let S := ⋃ s, Set.range (approx s)
  refine ⟨⟨S, Set.countable_iUnion (fun s => Set.countable_range (approx s)), ?_⟩⟩
  intro a
  have hsum := (lp.hasSum_single (E := fun _ : ℕ => ℝ) (by simp : (1 : ℝ≥0∞) ≠ ⊤) a)
  apply isClosed_closure.mem_of_tendsto hsum
  apply Eventually.of_forall
  intro s
  let build (b : s → ℝ) : LengthSequence := ∑ i : s, lp.single 1 (i : ℕ) (b i)
  have hbuild : Continuous build :=
    continuous_finsetSum _ fun i _ =>
      ((lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 1) (i : ℕ)).continuous.comp
        (continuous_apply i))
  have hdense : DenseRange (fun q : s → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  rw [← Finset.sum_attach]
  apply closure_mono (Set.subset_iUnion (fun s => Set.range (approx s)) s)
  have hh := hbuild.range_subset_closure_image_dense hdense (Set.mem_range_self (fun i : s => a i))
  rwa [← Set.range_comp] at hh

private abbrev Site (d : ℕ) := LengthSequence × MarkVector d

private def samples {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (outside : Path (Site d)) (H : Finset ℤ) (A : ℕ → LengthSequence) (n : ℕ) :
    H → Site d :=
  finiteProjection H (shiftedRow
    (MarksSpec.extendObservation N (fun m => (A m, centeredMarkSum N b m)) outside) n)

private theorem samples_dist {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (outside : Path (Site d)) (H : Finset ℤ) (A B : ℕ → LengthSequence) (n : ℕ)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : H, goodShift N n i →
      ‖A ((n : ℤ) + i).toNat - B ((n : ℤ) + i).toNat‖ ≤ r) :
    dist (samples N b outside H A n) (samples N b outside H B n) ≤ r := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  intro i
  change ‖MarksSpec.extendObservation N (fun m => (A m, centeredMarkSum N b m)) outside ((n : ℤ) + i)
       - MarksSpec.extendObservation N (fun m => (B m, centeredMarkSum N b m)) outside ((n : ℤ) + i)‖ ≤ r
  by_cases hi : goodShift N n i
  · rw [MarksSpec.extendObservation, ite_eq_left hi, MarksSpec.extendObservation, ite_eq_left hi]
    simpa [Prod.norm_def, hr] using h i hi
  · rw [MarksSpec.extendObservation, ite_eq_right hi, MarksSpec.extendObservation, ite_eq_right hi, sub_self, norm_zero]
    exact hr

private theorem integral_prefix (N : ℕ+) (g : ℕ → ℝ) :
    (∫ n, g n ∂(uniformPrefix N : Measure ℕ)) =
      (∑ n ∈ Finset.Icc 1 (N : ℕ), g n) / (N : ℝ) := by
  let s := Finset.Icc 1 (N : ℕ)
  have hg : IntegrableOn g (s : Set ℕ) Measure.count := by
    rw [show (s : Set ℕ) = ⋃ n ∈ s, ({n} : Set ℕ) by ext; simp]
    exact integrableOn_finset_iUnion.mpr fun n _ =>
      integrableOn_singleton (by simp) (by simp)
  change (∫ n, g n ∂ProbabilityTheory.uniformOn (Set.Icc 1 (N : ℕ))) = _
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond, integral_smul_measure]
  rw [← Finset.coe_Icc]
  change ((Measure.count (s : Set ℕ))⁻¹).toReal • (∫ n in (s : Set ℕ), g n ∂Measure.count) = _
  rw [setIntegral_finset s hg, Measure.count_apply_finset]
  simp [s, measureReal_def, Nat.card_Icc, div_eq_inv_mul]

private theorem bounded_test_integral_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β] (μ : ProbabilityMeasure α) {g : α → β}
    (hg : Measurable g) (f : β →ᵇ ℝ) :
    (∫ x, f x ∂(μ.map g : Measure β)) = ∫ x, f (g x) ∂(μ : Measure α) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hg.aemeasurable f.continuous.measurable.aestronglyMeasurable]

private theorem observed_finite_eq {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (outside : Path (Site d)) (H : Finset ℤ) :
    finiteMarginal H (observedLaw N b outside) =
      (uniformPrefix N).map (samples N b outside H primeFactorLengths) := by
  apply Subtype.ext
  change ((uniformPrefix N : Measure ℕ).map
    (shiftedRow (MarksSpec.extendObservation N (fun m => (primeFactorLengths m, centeredMarkSum N b m))
      outside))).map (finiteProjection H) = (uniformPrefix N : Measure ℕ).map _
  exact Measure.map_map (Measurable.of_eval fun i : H => measurable_pi_apply (i : ℤ))
    (measurable_of_countable _)

private theorem finite_truncation_error {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (outside : Path (Site d)) (H : Finset ℤ) (δ C : ℝ)
    (f : (H → Site d) →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (hC : ∀ h : H, (∑ n ∈ Finset.Icc 1 (N : ℕ),
      if goodShift N n h then truncationError N ((n : ℤ) + h).toNat δ else 0) /
      (N : ℝ) ≤ δ + C / Real.log (N : ℝ)) :
    |(∫ n, f (samples N b outside H (primeFactorLengthsAt N) n) ∂(uniformPrefix N : Measure ℕ)) -
      (∫ x, f x ∂(TruncatedListsSpec.finiteLaw δ N b outside H : Measure _))| ≤
        (L : ℝ) * (H.card : ℝ) * (δ + C / Real.log (N : ℝ)) := by
  let err (n : ℕ) (h : H) :=
    if goodShift N n h then truncationError N ((n : ℤ) + h).toNat δ else 0
  have herr (n : ℕ) (h : H) : 0 ≤ err n h := by
    dsimp [err, truncationError]
    split <;> positivity
  change |(∫ n, _ ∂(uniformPrefix N : Measure ℕ)) -
      (∫ x, f x ∂((uniformPrefix N).map
        (samples N b outside H (fun m => truncateLengths δ (primeFactorLengthsAt N m))) : Measure _))| ≤ _
  rw [bounded_test_integral_map _ (measurable_of_countable _) f, integral_prefix, integral_prefix,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N)]
  calc
    _ ≤ (∑ n ∈ Finset.Icc 1 (N : ℕ), (L : ℝ) * ∑ h : H, err n h) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro n _
      rw [← Real.dist_eq]
      apply hf.dist_le_mul_of_le
      apply samples_dist _ _ _ _ _ _ _ (Finset.sum_nonneg fun h _ => herr n h)
      intro h hh
      have hle := Finset.single_le_sum (f := err n) (fun i _ => herr n i) (Finset.mem_univ h)
      change (if goodShift N n h then truncationError N ((n : ℤ) + h).toNat δ else 0) ≤ _ at hle
      rw [ite_eq_left hh] at hle
      exact hle
    _ = (L : ℝ) * ∑ h : H, (∑ n ∈ Finset.Icc 1 (N : ℕ), err n h) / (N : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        using (Finset.sum_le_sum fun (h : H) (_ : h ∈ Finset.univ) => hC h)

private theorem integral_test_diff_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β] (μ : ProbabilityMeasure α) (f : β →ᵇ ℝ)
    {a b : α → β} (ha : Measurable a) (hb : Measurable b)
    {g : α → ℝ} (hg : Integrable g (μ : Measure α))
    (hle : ∀ x, |f (a x) - f (b x)| ≤ g x) :
    |(∫ x, f (a x) ∂(μ : Measure α)) - (∫ x, f (b x) ∂(μ : Measure α))| ≤
      ∫ x, g x ∂(μ : Measure α) := by
  have hai := (integrable_map_measure f.continuous.measurable.aestronglyMeasurable
    ha.aemeasurable).mp (f.integrable (μ := (μ : Measure α).map a))
  have hbi := (integrable_map_measure f.continuous.measurable.aestronglyMeasurable
    hb.aemeasurable).mp (f.integrable (μ := (μ : Measure α).map b))
  change Integrable (fun x => f (a x)) _ at hai
  change Integrable (fun x => f (b x)) _ at hbi
  rw [← integral_sub hai hbi]
  exact abs_integral_le_integral_abs.trans (integral_mono (hai.sub hbi).abs hg hle)

private theorem renormalization_error {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d)
    (outside : ℕ → Path (Site d)) (H : Finset ℤ)
    (f : (H → Site d) →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    Tendsto (fun j =>
      (∫ n, f (samples (N j) (M.marks j) (outside j) H primeFactorLengths n)
        ∂(uniformPrefix (N j) : Measure ℕ)) -
      (∫ n, f (samples (N j) (M.marks j) (outside j) H (primeFactorLengthsAt (N j)) n)
        ∂(uniformPrefix (N j) : Measure ℕ))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * ((L : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hLη : (L : ℝ) * η < ε := by
    dsimp [η]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [L.coe_nonneg]
  let E (j : ℕ) : Set ℕ := {n | ∃ h ∈ H, η <
    ‖MarksSpec.extendObservation (N j) primeFactorLengths (fun i => (outside j i).1) ((n : ℤ) + h) -
      MarksSpec.extendObservation (N j) (primeFactorLengthsAt (N j))
        (fun i => (outside j i).1) ((n : ℤ) + h)‖}
  have ht : Tendsto (fun j => (uniformPrefix (N j) : Measure ℕ).real (E j)) atTop (𝓝 0) :=
    primeListRenormalizationInProbability H N M.cutoff_tendsto
      (fun j i => (outside j i).1) (fun j i => (outside j i).1) η hη
  have hev := ((ht.const_mul (2 * ‖f‖)).const_add ((L : ℝ) * η)).eventually_lt_const
    (show (L : ℝ) * η + (2 * ‖f‖) * 0 < ε by simpa using hLη)
  filter_upwards [hev] with j hj
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ hj
  let μ := uniformPrefix (N j)
  have hE : MeasurableSet (E j) := (Set.to_countable _).measurableSet
  have hi : Integrable ((E j).indicator (fun _ => 2 * ‖f‖)) (μ : Measure ℕ) :=
    (integrable_const _).indicator hE
  have heq : (∫ n, (L : ℝ) * η + (E j).indicator (fun _ => 2 * ‖f‖) n ∂(μ : Measure ℕ)) =
      (L : ℝ) * η + (2 * ‖f‖) * (μ : Measure ℕ).real (E j) := by
    rw [integral_add (integrable_const _) hi, integral_indicator_const _ hE]
    simp [smul_eq_mul, mul_comm]
  rw [← heq]
  apply integral_test_diff_le μ f (measurable_of_countable _) (measurable_of_countable _)
    ((integrable_const _).add hi)
  intro n
  simp only [Pi.add_apply]
  by_cases hn : n ∈ E j
  · rw [Set.indicator_of_mem hn]
    calc
      _ ≤ |f _| + |f _| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by
        have ha := f.norm_coe_le_norm (samples (N j) (M.marks j) (outside j) H primeFactorLengths n)
        have hb := f.norm_coe_le_norm
          (samples (N j) (M.marks j) (outside j) H (primeFactorLengthsAt (N j)) n)
        simp only [Real.norm_eq_abs] at ha hb
        linarith
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · rw [Set.indicator_of_notMem hn, add_zero]
    rw [← Real.dist_eq]
    apply hf.dist_le_mul_of_le
    apply samples_dist _ _ _ _ _ _ _ hη.le
    intro h hh
    have hle := not_lt.mp (fun he => hn ⟨h, h.property, he⟩)
    rw [MarksSpec.extendObservation, ite_eq_left hh, MarksSpec.extendObservation, ite_eq_left hh] at hle
    exact hle

private theorem limit_truncation_error {d : ℕ} (H : Finset ℤ) (cov : MarkCovariance d)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (f : (H → Site d) →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f) :
    |(∫ x, f x ∂(TruncatedListsSpec.limitLaw δ H cov : Measure _)) -
      (∫ x, f x ∂(finiteMarginal H (iid (siteLaw cov)) : Measure _))| ≤
      (L : ℝ) * (H.card : ℝ) * δ := by
  let μ := finiteMarginal H (iid (siteLaw cov))
  let π := (poissonDirichletOne : Measure LengthSequence)
  let G := (markGaussian cov : Measure (MarkVector d))
  let t (a : Site d) := (truncateLengths δ a.1, a.2)
  let T (x : H → Site d) (h : H) := t (x h)
  have ht : Measurable t := ((measurable_truncateLengths δ).comp measurable_fst).prodMk measurable_snd
  have hT : Measurable T := Measurable.of_eval fun h => ht.comp (measurable_pi_apply h)
  have hμ : (μ : Measure _) = Measure.pi (fun _ : H => π.prod G) :=
    (eq_iid_iff_finiteMarginals _ _).mp rfl H
  have hmap : TruncatedListsSpec.limitLaw δ H cov = μ.map T := by
    apply Subtype.ext
    change Measure.pi (fun _ : H => (π.map (truncateLengths δ)).prod G) =
      (μ : Measure (H → Site d)).map T
    rw [hμ, Measure.pi_map_pi (fun _ : H => ht.aemeasurable)]
    have ht_eq : Prod.map (truncateLengths δ) (id : MarkVector d → MarkVector d) = t := by
      funext a
      cases a
      rfl
    have hsite : (π.map (truncateLengths δ)).prod G = (π.prod G).map t := by
      simpa only [Measure.map_id, ht_eq] using
        (Measure.map_prod_map π G (measurable_truncateLengths δ) measurable_id)
    rw [hsite]
  rw [hmap, bounded_test_integral_map _ hT f]
  let e (a : LengthSequence) := ‖a - truncateLengths δ a‖
  obtain ⟨hei, he⟩ := poissonDirichletOne_meanDiscardedMass δ hδ hδ₁
  have hp (h : H) : MeasurePreserving (fun x : H → Site d => (x h).1) (μ : Measure _) π := by
    rw [hμ]
    exact (measurePreserving_fst (μ := π) (ν := G)).comp
      (measurePreserving_eval (fun _ : H => π.prod G) h)
  have hi (h : H) : Integrable (fun x : H → Site d => e (x h).1) (μ : Measure _) :=
    (hp h).integrable_comp_of_integrable hei
  have hint (h : H) : (∫ x : H → Site d, e (x h).1 ∂(μ : Measure (H → Site d))) = δ := by
    calc
      _ = ∫ a, e a ∂π := by
        symm
        conv_lhs => rw [← (hp h).map_eq]
        exact integral_map (hp h).measurable.aemeasurable
          ((hp h).map_eq.symm ▸ hei.aestronglyMeasurable)
      _ = δ := he
  have heq : (∫ x : H → Site d, (L : ℝ) * ∑ h : H, e (x h).1 ∂(μ : Measure (H → Site d))) =
      (L : ℝ) * (H.card : ℝ) * δ := by
    rw [integral_const_mul, integral_finsetSum _ fun h _ => hi h]
    simp [hint, ← mul_assoc]
  rw [← heq]
  apply integral_test_diff_le μ f hT measurable_id
    ((integrable_finsetSum _ fun h _ => hi h).const_mul L)
  intro x
  rw [← Real.dist_eq]
  apply hf.dist_le_mul_of_le
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  intro h
  have hle := Finset.single_le_sum (f := fun i : H => e (x i).1)
    (fun i _ => norm_nonneg _) (Finset.mem_univ h)
  simpa [T, t, e, Prod.norm_def, max_eq_left (norm_nonneg _), norm_sub_rev] using hle

private theorem tendsto_of_truncations {a b : ℕ → ℝ} {c : ℝ → ℕ → ℝ}
    {z : ℝ → ℝ} {w K : ℝ} {err : ℕ → ℝ} (hK : 0 ≤ K)
    (hab : Tendsto (fun j => a j - b j) atTop (𝓝 0))
    (herr : Tendsto err atTop (𝓝 0))
    (hbc : ∀ δ, 0 < δ → δ < 1 →
      ∀ᶠ j in atTop, dist (b j) (c δ j) ≤ K * (δ + err j))
    (hcz : ∀ δ, 0 < δ → δ < 1 → Tendsto (c δ) atTop (𝓝 (z δ)))
    (hzw : ∀ δ, 0 < δ → δ < 1 → dist (z δ) w ≤ K * δ) :
    Tendsto a atTop (𝓝 w) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := min (1 / 2) (ε / (8 * (K + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have small : K * δ < ε / 4 := by
    calc
      K * δ ≤ K * (ε / (8 * (K + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK
      _ < ε / 4 := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith only [hK, hε, mul_nonneg hK hε.le]
  have hbound := ((herr.const_add δ).const_mul K).eventually_lt_const
    (show K * (δ + 0) < ε / 4 by simpa using small)
  filter_upwards [Metric.tendsto_nhds.mp hab (ε / 4) (by positivity), hbound,
    Metric.tendsto_nhds.mp (hcz δ hδ hδ₁) (ε / 4) (by positivity),
    hbc δ hδ hδ₁] with j hjab hjbound hjcz hjbc
  have hjab' : dist (a j) (b j) < ε / 4 := by simpa [Real.dist_eq] using hjab
  have hjbc' := hjbc.trans_lt hjbound
  have hjzw := (hzw δ hδ hδ₁).trans_lt small
  have hh := (dist_triangle (a j) (b j) w).trans
    (add_le_add_right (dist_triangle4 (b j) (c δ j) (z δ) w) _)
  linarith only [hh, hjab', hjbc', hjcz, hjzw]

set_option maxHeartbeats 500000 in
private theorem finite_weak_convergence
    (htrunc : TruncatedListsSpec.convergenceStatement)
    {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d)
    (outside : ℕ → Path (Site d)) (H : Finset ℤ) :
    ProcessSpec.WeakConverges atTop
      (fun j => finiteMarginal H (observedLaw (N j) (M.marks j) (outside j)))
      (finiteMarginal H (iid (siteLaw M.covariance))) := by
  classical
  unfold ProcessSpec.WeakConverges
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro g hg ⟨L, hLg⟩
  let f : (H → Site d) →ᵇ ℝ := ⟨⟨g, hLg.continuous⟩, hg⟩
  have hf : LipschitzWith L f := hLg
  let a (j : ℕ) := ∫ n, f (samples (N j) (M.marks j) (outside j) H primeFactorLengths n)
    ∂(uniformPrefix (N j) : Measure ℕ)
  let b (j : ℕ) := ∫ n, f (samples (N j) (M.marks j) (outside j) H (primeFactorLengthsAt (N j)) n)
    ∂(uniformPrefix (N j) : Measure ℕ)
  let c (δ : ℝ) (j : ℕ) :=
    ∫ x, f x ∂(TruncatedListsSpec.finiteLaw δ (N j) (M.marks j) (outside j) H : Measure _)
  let z (δ : ℝ) := ∫ x, f x ∂(TruncatedListsSpec.limitLaw δ H M.covariance : Measure _)
  let w := ∫ x, f x ∂(finiteMarginal H (iid (siteLaw M.covariance)) : Measure _)
  change Tendsto (fun j => ∫ x, f x ∂(finiteMarginal H
    (observedLaw (N j) (M.marks j) (outside j)) : Measure _)) atTop (𝓝 w)
  have hsample (j : ℕ) : (∫ x, f x ∂(finiteMarginal H
      (observedLaw (N j) (M.marks j) (outside j)) : Measure _)) = a j := by
    rw [observed_finite_eq, bounded_test_integral_map _ (measurable_of_countable _) f]
  simp only [hsample]
  obtain ⟨C, _, hC⟩ := expectedDiscardedPrimeMass
  have hab : Tendsto (fun j => a j - b j) atTop (𝓝 0) :=
    renormalization_error M outside H f hf
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp M.cutoff_tendsto
  have hlog : Tendsto (fun j => C / Real.log (N j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hNreal)
  apply tendsto_of_truncations (K := (L : ℝ) * (H.card : ℝ)) (b := b) (c := c) (z := z)
    (err := fun j => C / Real.log (N j : ℝ)) (by positivity) hab hlog
  · intro δ hδ hδ₁
    filter_upwards [M.cutoff_tendsto.eventually_ge_atTop 2] with j hj
    rw [Real.dist_eq]
    exact finite_truncation_error (N j) (M.marks j) (outside j) H δ C f hf
      (fun h => hC δ hδ hδ₁ (N j) h hj)
  · exact fun δ hδ hδ₁ => htrunc M δ hδ hδ₁ H outside f
  · intro δ hδ hδ₁
    rw [Real.dist_eq]
    exact limit_truncation_error H M.covariance hδ hδ₁ f hf

theorem rankedFactors_finite_conditional :
    TruncatedListsSpec.convergenceStatement → finiteConvergenceStatement := by
  intro htrunc N d M outside H
  exact (weakConverges_iff _ _ _).mp (finite_weak_convergence htrunc M outside H)

theorem rankedFactors_process_conditional :
    TruncatedListsSpec.convergenceStatement → processConvergenceStatement := by
  intro htrunc N d M outside
  apply (weakConverges_iff _ _ _).mp
  apply (weakConverges_iff_finiteMarginals _ _).mpr
  exact finite_weak_convergence htrunc M outside

end

end ShiftLimits.Ranked.RankedFactors

theorem _root_.«ShiftLimits».«Ranked».«RankedFactors».«rankedFactors_finite» : _root_.«ShiftLimits».«RankedFactorsSpec».«finiteConvergenceStatement» :=
  @_root_.«ShiftLimits».«Ranked».«RankedFactors».«rankedFactors_finite_conditional» (@_root_.«ShiftLimits».«Ranked».«TruncatedLists».«truncatedLists_convergence»)
theorem _root_.«ShiftLimits».«Ranked».«RankedFactors».«rankedFactors_process» : _root_.«ShiftLimits».«RankedFactorsSpec».«processConvergenceStatement» :=
  @_root_.«ShiftLimits».«Ranked».«RankedFactors».«rankedFactors_process_conditional» (@_root_.«ShiftLimits».«Ranked».«TruncatedLists».«truncatedLists_convergence»)
