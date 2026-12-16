import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.PrefixLimits
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Basic

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal BigOperators

namespace ShiftLimits

private theorem integral_uniformPrefix_eq_sum (N : ℕ+) (f : ℕ → ℝ) :
    (∫ n, f n ∂(uniformPrefix N : Measure ℕ)) =
      (∑ n ∈ Finset.range (N : ℕ), f (n + 1)) / (N : ℕ) := by
  let s := Finset.Icc 1 (N : ℕ)
  have hs : (s : Set ℕ) = Icc 1 (N : ℕ) := by simp [s]
  have hcard : s.card = (N : ℕ) := by simp [s]
  have hf : IntegrableOn f (s : Set ℕ) Measure.count := by
    refine Measure.integrableOn_of_bounded (by simp)
      (measurable_of_countable f).aestronglyMeasurable (M := ∑ i ∈ s, ‖f i‖) ?_
    rw [ae_restrict_iff' s.measurableSet]
    exact Eventually.of_forall fun i hi =>
      Finset.single_le_sum (fun j _ => norm_nonneg (f j)) hi
  change (∫ n, f n ∂uniformOn (Icc 1 (N : ℕ))) = _
  rw [← hs, uniformOn, ProbabilityTheory.cond, integral_smul_measure, setIntegral_finset s hf,
    Measure.count_apply_finset, hcard]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
  congr 1
  have heq : s = Finset.Ico 1 ((N : ℕ) + 1) := by
    ext n
    simp [s]
  rw [heq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm]

private theorem sum_translate_bound (n k : ℕ) (f : ℤ → ℝ) (M : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ Finset.range n, f ((i : ℤ) + 1 + k)) -
      (∑ i ∈ Finset.range n, f ((i : ℤ) + 1))‖ ≤ 2 * (k : ℝ) * M := by
  let S (j : ℕ) := ∑ i ∈ Finset.range n, f ((i : ℤ) + 1 + j)
  change ‖S k - S 0‖ ≤ _
  have hstep (j : ℕ) : ‖S (j + 1) - S j‖ ≤ 2 * M := by
    have hsum : S (j + 1) - S j = f ((n : ℤ) + 1 + j) - f (1 + j) := by
      unfold S
      rw [← Finset.sum_sub_distrib]
      convert Finset.sum_range_sub (fun i => f ((i : ℤ) + 1 + j)) n using 1
      · apply Finset.sum_congr rfl
        intro i _
        push_cast
        congr 2
        ring
      · simp
    rw [hsum]
    exact (norm_sub_le _ _).trans (by linarith [hf ((n : ℤ) + 1 + j), hf (1 + j)])
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        ‖S (k + 1) - S 0‖ ≤ ‖S (k + 1) - S k‖ + ‖S k - S 0‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ 2 * M + 2 * (k : ℝ) * M := add_le_add (hstep k) ih
        _ = 2 * ((k + 1 : ℕ) : ℝ) * M := by push_cast; ring

theorem uniformPrefix_translation_bound : PrefixLimitsSpec.translationStatement := by
  intro N b f M hf
  simp only [integral_uniformPrefix_eq_sum, ← sub_div, norm_div, Real.norm_natCast,
    Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  cases b with
  | ofNat k => simpa using sum_translate_bound (N : ℕ) k f M hf
  | negSucc k =>
      let g (i : ℤ) := f (i + Int.negSucc k)
      have h := sum_translate_bound (N : ℕ) (k + 1) g M (fun i => hf _)
      rw [norm_sub_rev] at h
      have hc (i : ℕ) : (i : ℤ) + 1 + (↑(k + 1) : ℤ) + Int.negSucc k = (i : ℤ) + 1 := by
        omega
      simpa only [g, hc, Int.natAbs_negSucc] using h

theorem uniformPrefix_boundary_bound : PrefixLimitsSpec.boundaryStatement := by
  intro E a a' N H hagree
  classical
  let C := ∑ h ∈ H, h.natAbs
  let s := Finset.Icc 1 (N : ℕ)
  let t := Finset.Icc 1 C ∪ Finset.Ico ((N : ℕ) + 1 - C) ((N : ℕ) + 1)
  let A := {n | finiteProjection H (shiftedRow a n) ≠ finiteProjection H (shiftedRow a' n)}
  have hsub : (s : Set ℕ) ∩ A ⊆ (t : Set ℕ) := by
    intro n hn
    have hs := Finset.mem_Icc.mp hn.1
    by_contra hn'
    have hlo : C < n := by
      by_contra! h
      exact hn' (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hs.1, h⟩))
    have hhi : n + C ≤ (N : ℕ) := by
      by_contra! h
      exact hn' (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    apply hn.2
    funext h
    have habs : h.val.natAbs ≤ C := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h.property
    change a ((n : ℤ) + h.val) = a' ((n : ℤ) + h.val)
    exact hagree _ ⟨by omega, by omega⟩
  have hcard : t.card ≤ 2 * C := by
    refine Finset.card_union_le _ _ |>.trans ?_
    simp only [Nat.card_Icc, Nat.card_Ico]
    omega
  have hs : (s : Set ℕ) = Icc 1 (N : ℕ) := by simp [s]
  change uniformOn (Icc 1 (N : ℕ)) A ≤ _
  rw [← hs, ← uniformOn_inter_self s.finite_toSet]
  refine (measure_mono hsub).trans ?_
  rw [uniformOn_apply_finset]
  have hst : (s ∩ t).card ≤ 2 * C :=
    (Finset.card_le_card Finset.inter_subset_right).trans hcard
  rw [show s.card = (N : ℕ) by simp [s]]
  have hst' : ((s ∩ t).card : ℝ≥0∞) ≤ ((2 * C : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hst
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hst' (show 0 ≤ (((N : ℕ) : ℝ≥0∞)⁻¹) from zero_le)

private theorem tendsto_of_prefix_test_bound {N : ℕ → ℕ+} {x y : ℕ → ℝ}
    {z C : ℝ} (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hx : Tendsto x atTop (𝓝 z)) (h : ∀ j, ‖y j - x j‖ ≤ C / (N j : ℕ)) :
    Tendsto y atTop (𝓝 z) := by
  have hC : Tendsto (fun j => C / ((N j : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat C).comp hN
  have hzero : Tendsto (fun j => y j - x j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) h hC
  simpa using hzero.add hx

theorem stationary_of_isShiftLimitAlong : PrefixLimitsSpec.stationaryStatement := by
  intro E _ _ _ _ rows N μ h
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2
    (continuous_shift (E := E))
  have ht : WeakConverges atTop (fun j => (empiricalLaw (rows j) (N j)).map shift) μ := by
    refine (weakConverges_iff _ _ _).mpr fun f => ?_
    apply tendsto_of_prefix_test_bound (C := 2 * ‖f‖) h.1 ((weakConverges_iff _ _ _).mp h.2 f)
    intro j
    have hbound := uniformPrefix_translation_bound (N j) 1
      (fun n => f (fun i => rows j (n + i))) ‖f‖ (fun n => f.norm_coe_le_norm _)
    rw [ProbabilityMeasure.toMeasure_map _,
      integral_map measurable_shift.aemeasurable f.continuous.aestronglyMeasurable]
    change ‖(∫ x, f (shift x) ∂((uniformPrefix (N j)).map (shiftedRow (rows j)) : Measure (Path E))) -
      (∫ x, f x ∂((uniformPrefix (N j)).map (shiftedRow (rows j)) : Measure (Path E)))‖ ≤ _
    simp only [ProbabilityMeasure.toMeasure_map _]
    rw [integral_map (measurable_shiftedRow _).aemeasurable
          (show AEStronglyMeasurable (fun x => f (shift x)) _ from
            (f.continuous.comp continuous_shift).aestronglyMeasurable),
      integral_map (measurable_shiftedRow _).aemeasurable f.continuous.aestronglyMeasurable]
    change ‖(∫ n : ℕ, f (fun i => rows j ((n : ℤ) + (i + 1)))
        ∂(uniformPrefix (N j) : Measure ℕ)) -
      (∫ n : ℕ, f (fun i => rows j ((n : ℤ) + i))
        ∂(uniformPrefix (N j) : Measure ℕ))‖ ≤ _
    simpa only [Int.natAbs_one, Nat.cast_one, mul_one, add_assoc, add_comm (1 : ℤ)] using hbound
  exact tendsto_nhds_unique hs ht


private theorem integral_boundary_bound {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (a a' : Path E) (N : ℕ+) (H : Finset ℤ)
    (hagree : ∀ i ∈ Icc (1 : ℤ) ((N : ℕ) : ℤ), a i = a' i)
    (f : BoundedContinuousFunction (H → E) ℝ) :
    ‖(∫ x, f x ∂(finiteMarginal H (empiricalLaw a' N) : Measure (H → E))) -
      (∫ x, f x ∂(finiteMarginal H (empiricalLaw a N) : Measure (H → E)))‖ ≤
      (2 * ‖f‖ * ((2 * (∑ h ∈ H, h.natAbs) : ℕ) : ℝ)) / (N : ℕ) := by
  let ν : Measure ℕ := uniformPrefix N
  have hmap (r : Path E) :
      (∫ x, f x ∂(finiteMarginal H (empiricalLaw r N) : Measure (H → E))) =
        ∫ n, f (finiteProjection H (shiftedRow r n)) ∂ν := by
    change ∫ x, f x ∂(ν.map (shiftedRow r)).map (finiteProjection H) = _
    rw [Measure.map_map (measurable_finiteProjection H) (measurable_shiftedRow r)]
    exact integral_map (measurable_of_countable _).aemeasurable
      f.continuous.aestronglyMeasurable
  rw [hmap, hmap]
  let g (r : Path E) (n : ℕ) := f (finiteProjection H (shiftedRow r n))
  let A := {n | finiteProjection H (shiftedRow a n) ≠ finiteProjection H (shiftedRow a' n)}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have : IsProbabilityMeasure ν := (uniformPrefix N).prop
  have hg (r : Path E) : Integrable (g r) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun _ => f.norm_coe_le_norm _)
  change ‖(∫ n, g a' n ∂ν) - (∫ n, g a n ∂ν)‖ ≤ _
  rw [← integral_sub (hg a') (hg a)]
  have hdiff : (fun n => g a' n - g a n) = A.indicator (fun n => g a' n - g a n) := by
    funext n
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hn]
      have heq : finiteProjection H (shiftedRow a n) = finiteProjection H (shiftedRow a' n) :=
        not_ne_iff.mp hn
      simp [g, heq]
  conv_lhs => rw [hdiff, integral_indicator hA]
  have hnorm : ‖∫ n in A, g a' n - g a n ∂ν‖ ≤ 2 * ‖f‖ * ν.real A := by
    have hb (n : ℕ) : ‖g a' n - g a n‖ ≤ 2 * ‖f‖ :=
      (norm_sub_le _ _).trans (by
        have h₁ : ‖g a' n‖ ≤ ‖f‖ := f.norm_coe_le_norm _
        have h₂ : ‖g a n‖ ≤ ‖f‖ := f.norm_coe_le_norm _
        linarith)
    simpa only [measureReal_def, Measure.restrict_apply_univ] using
      (norm_integral_le_of_norm_le_const (μ := ν.restrict A) (Eventually.of_forall hb))
  refine hnorm.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hprob := uniformPrefix_boundary_bound a a' N H hagree
  have hfinite : (((2 * (∑ h ∈ H, h.natAbs) : ℕ) : ℝ≥0∞) /
      ((N : ℕ) : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast N.ne_zero)
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono hfinite hprob

theorem isShiftLimitAlong_iff_agree_on_prefix : PrefixLimitsSpec.conventionStatement := by
  intro E _ _ _ _ rows rows' N μ hagree
  have transfer (r r' : ℕ → Path E)
      (hr : ∀ j i, i ∈ Icc (1 : ℤ) ((N j : ℕ) : ℤ) → r j i = r' j i)
      (hlim : IsShiftLimitAlong r N μ) : IsShiftLimitAlong r' N μ := by
    refine ⟨hlim.1, (weakConverges_iff_finiteMarginals _ _).mpr fun H => ?_⟩
    have hH := (weakConverges_iff_finiteMarginals _ _).mp hlim.2 H
    refine (weakConverges_iff _ _ _).mpr fun f => ?_
    exact tendsto_of_prefix_test_bound hlim.1 ((weakConverges_iff _ _ _).mp hH f)
      (fun j => integral_boundary_bound (r j) (r' j) (N j) H (hr j) f)
  exact ⟨transfer rows rows' hagree, transfer rows' rows (fun j i hi => (hagree j i hi).symm)⟩

private theorem polishSpace_of_compact_metrizable (E : Type*) [TopologicalSpace E]
    [MetrizableSpace E] [CompactSpace E] : PolishSpace E := by
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  infer_instance

theorem exists_shiftLimit_subsequence : PrefixLimitsSpec.subsequenceStatement := by
  intro E _ _ _ _ _ rows N hN
  let : PolishSpace E := polishSpace_of_compact_metrizable E
  obtain ⟨μ, φ, hφ, hμ⟩ :=
    SeqCompactSpace.tendsto_subseq (fun j => empiricalLaw (rows j) (N j))
  have hlim : IsShiftLimitAlong (rows ∘ φ) (N ∘ φ) μ := ⟨hN.comp hφ.tendsto_atTop, hμ⟩
  exact ⟨φ, μ, hφ, hlim, stationary_of_isShiftLimitAlong _ _ _ hlim⟩

theorem exists_jointShiftLimit_subsequence : PrefixLimitsSpec.jointSubsequenceStatement := by
  intro ι _ E _ _ _ _ _ rows N hN
  let (a : ι) : PolishSpace (E a) := polishSpace_of_compact_metrizable (E a)
  obtain ⟨φ, μ, hφ, hlim, hstat⟩ :=
    exists_shiftLimit_subsequence (fun j => jointPath (rows j)) N hN
  refine ⟨φ, μ, hφ, hlim, hstat, fun a ν hν => ?_⟩
  have hcont : Continuous (componentPath a : JointPath E → Path (E a)) :=
    continuous_pi fun i => (continuous_apply a).comp (continuous_apply i)
  have hpush (j : ℕ) :
      processMarginal a (empiricalLaw (jointPath (rows j)) (N j)) =
        empiricalLaw (rows j a) (N j) := by
    apply Subtype.ext
    exact Measure.map_map (measurable_componentPath a) (measurable_shiftedRow _)
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim.2 hcont
  change Tendsto (fun j => processMarginal a
    (empiricalLaw (jointPath (rows (φ j))) (N (φ j)))) atTop
    (𝓝 (processMarginal a μ)) at hm
  simp only [hpush] at hm
  exact tendsto_nhds_unique hm (hν.2.comp hφ.tendsto_atTop)

end ShiftLimits
