import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MSmallCells
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MMatchCells
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCloseLaws
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Sequences

/-! Narrow and quadratic Wasserstein convergence on a compact metric space. -/

open Filter MeasureTheory Set
open scoped Topology BigOperators

universe u

namespace Geo05

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

private theorem w2_tendsto_of_narrow {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun j => W2 (μs j) μ) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun j =>
    hb.trans_le (w2_nonneg _ _), fun b hb => ?_⟩
  let ε := b / 2
  have hε : 0 < ε := half_pos hb
  have hεb : ε < b := half_lt_self hb
  obtain ⟨n, A, hdisj, hcover, hA⟩ := exists_small_cells μ hε
  have hdist (i : Fin n) (x : X) (hx : x ∈ A i) (y : X) (hy : y ∈ A i) :
      dist x y ≤ ε :=
    (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ (A i))) hx hy).trans (hA i).2.2.1
  have hcost (j : ℕ) :
      W2 (μs j) μ ^ 2 ≤ ε ^ 2 + (Metric.diam (univ : Set X)) ^ 2 *
        ((∑ i, |(μs j).toMeasure.real (A i) - μ.toMeasure.real (A i)|) / 2) := by
    obtain ⟨π, hπ, hπcost⟩ :=
      exists_coupling_cost_le_of_partition (μs j) μ A ε hε.le
        (fun i => (hA i).2.1) hdisj hcover hdist
    exact (w2_sq_le_transportCost (μs j) μ π hπ).trans hπcost
  have hmass (i : Fin n) :
      Tendsto (fun j => |(μs j).toMeasure.real (A i) - μ.toMeasure.real (A i)|)
        atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using
      ((tendsto_small_cell_mass h (hA i).2.2.2).sub
        (tendsto_const_nhds (x := μ.toMeasure.real (A i)))).abs
  have hsum :
      Tendsto (fun j => ∑ i, |(μs j).toMeasure.real (A i) - μ.toMeasure.real (A i)|)
        atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hmass i)
  have hbound :
      Tendsto (fun j => ε ^ 2 + (Metric.diam (univ : Set X)) ^ 2 *
        ((∑ i, |(μs j).toMeasure.real (A i) - μ.toMeasure.real (A i)|) / 2))
        atTop (𝓝 (ε ^ 2)) := by
    simpa only [zero_div, mul_zero, add_zero] using
      (tendsto_const_nhds.add ((hsum.div_const (2 : ℝ)).const_mul
        (Metric.diam (univ : Set X) ^ 2)))
  filter_upwards [(tendsto_order.1 hbound).2 _ (pow_lt_pow_left₀ hεb hε.le (by decide : 2 ≠ 0))]
    with j hj
  by_contra! hbj
  exact (not_lt_of_ge (pow_le_pow_left₀ hb.le hbj 2)) ((hcost j).trans_lt hj)

private theorem optimalCoupling_tail_bound {μ ν : ProbabilityMeasure X}
    {π : ProbabilityMeasure (X × X)} (hπ : IsOptimalCoupling μ ν π)
    {ε : ℝ} (hε : 0 < ε) :
    π.toMeasure.real {z | ε ≤ dist z.1 z.2} ≤ W2 μ ν ^ 2 / ε ^ 2 := by
  have hc : Continuous (fun z : X × X => dist z.1 z.2 ^ (2 : ℕ)) :=
    (continuous_fst.dist continuous_snd).pow 2
  have hi : Integrable (fun z : X × X => dist z.1 z.2 ^ (2 : ℕ)) π.toMeasure :=
    hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun z : X × X => sq_nonneg (dist z.1 z.2)) hi (ε ^ 2)
  have hset : {z : X × X | ε ^ 2 ≤ dist z.1 z.2 ^ (2 : ℕ)} =
      {z | ε ≤ dist z.1 z.2} := by
    ext z
    exact ⟨fun hz => le_of_not_gt fun hlt =>
      (not_le_of_gt (pow_lt_pow_left₀ hlt dist_nonneg (by decide : 2 ≠ 0))) hz,
      fun hz => pow_le_pow_left₀ hε.le hz 2⟩
  change ε ^ 2 * π.toMeasure.real _ ≤ transportCost π at hmarkov
  rw [hset, (isOptimalCoupling_iff_cost_eq_w2_sq μ ν π hπ.1).mp hπ] at hmarkov
  exact (le_div_iff₀ (pow_pos hε 2)).2 (by simpa only [mul_comm] using hmarkov)

private theorem narrow_tendsto_of_w2 {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto (fun j => W2 (μs j) μ) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 μ) := by
  choose π hπ using fun j => exists_optimalCoupling (μs j) μ
  have htail (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun j => (π j).toMeasure {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0) := by
    have hupper : Tendsto (fun j => W2 (μs j) μ ^ 2 / ε ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), zero_div] using (h.pow 2).div_const (ε ^ 2)
    have hreal :
        Tendsto (fun j => (π j).toMeasure.real {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ => ENNReal.toReal_nonneg) (fun j => optimalCoupling_tail_bound (hπ j) hε)
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_zero]
      using ENNReal.tendsto_ofReal hreal
  exact (tendsto_iff_of_close_couplings μs (fun _ => μ) π (fun j => (hπ j).1) htail μ).2
    tendsto_const_nhds

/-- Narrow convergence and convergence in quadratic Wasserstein distance agree. -/
theorem tendsto_narrow_iff_w2 (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X) :
    Tendsto μs atTop (𝓝 μ) ↔ Tendsto (fun j => W2 (μs j) μ) atTop (𝓝 0) :=
  ⟨w2_tendsto_of_narrow, narrow_tendsto_of_w2⟩

namespace WassersteinSpace

/-- A metric with the prescribed distances induces the narrow topology via the law map. -/
theorem isHomeomorph_equiv_of_dist (m : MetricSpace (WassersteinSpace X))
    (hd : ∀ a b : WassersteinSpace X, @dist _ m.toPseudoMetricSpace.toDist a b =
      W2 (equivProbabilityMeasure X a) (equivProbabilityMeasure X b)) :
    @IsHomeomorph _ _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance (equivProbabilityMeasure X) := by
  let _ := m
  let e := equivProbabilityMeasure X
  have hseq (as : ℕ → WassersteinSpace X) (a : WassersteinSpace X) :
      Tendsto (e ∘ as) atTop (𝓝 (e a)) ↔ Tendsto as atTop (𝓝 a) := by
    rw [tendsto_narrow_iff_w2, tendsto_iff_dist_tendsto_zero (f := as) (a := a)]
    simp only [hd, Function.comp_apply, e]
  let h : WassersteinSpace X ≃ₜ ProbabilityMeasure X :=
    { toEquiv := e
      continuous_toFun := continuous_iff_seqContinuous.mpr fun {as a} ha => (hseq as a).2 ha
      continuous_invFun := continuous_iff_seqContinuous.mpr fun {μs μ} hμ => by
        apply (hseq (e.symm ∘ μs) (e.symm μ)).1
        simpa only [Function.comp_def, Equiv.apply_symm_apply] using hμ }
  exact h.isHomeomorph

/-- Every metric realizing the quadratic Wasserstein distances makes the law copy compact. -/
theorem compactSpace_of_dist (m : MetricSpace (WassersteinSpace X))
    (hd : ∀ a b : WassersteinSpace X, @dist _ m.toPseudoMetricSpace.toDist a b =
      W2 (equivProbabilityMeasure X a) (equivProbabilityMeasure X b)) :
    @CompactSpace _ m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ := m
  exact ((isHomeomorph_equiv_of_dist m hd).homeomorph (equivProbabilityMeasure X)).symm.compactSpace

/-- The canonical equivalence from the Wasserstein space to the narrow space of laws. -/
noncomputable def homeomorphProbabilityMeasure : WassersteinSpace X ≃ₜ ProbabilityMeasure X :=
  (isHomeomorph_equiv_of_dist instMetricSpace dist_eq_w2).homeomorph (equivProbabilityMeasure X)

instance instCompactSpace : CompactSpace (WassersteinSpace X) :=
  compactSpace_of_dist instMetricSpace dist_eq_w2

end WassersteinSpace

end Geo05
