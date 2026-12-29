import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Quadrature
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_LP_OBSTRUCTION

open MeasureTheory Filter Topology
open scoped ENNReal
namespace JointExpansions.AN13.Quadrature

private theorem vanishing_tents {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (ht : p ≠ ∞)
    (g : ℕ → ℝ → ℝ) (hc : ∀ k, Continuous (g k))
    (hb : ∀ k, ∀ᵐ x ∂μ, ‖g k x‖ ≤ 1)
    (hz : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, g k x = 0)
    (hm : ∀ k, MemLp (g k) p μ) :
    Tendsto (fun k => (hm k).toLp _) atTop (𝓝 0) := by
  have hp0 := (zero_lt_one.trans_le hp.out).ne'
  have hpos := ENNReal.toReal_pos hp0 ht
  have hi : Tendsto (fun k => ∫⁻ x, ‖g k x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    have hd := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun k x => ‖g k x‖ₑ ^ p.toReal) (f := fun _ => 0) (fun _ => 1)
      (fun k => ((hc k).measurable.enorm).pow_const _) (by
        intro k
        filter_upwards [hb k] with x hx
        have he : ‖g k x‖ₑ ≤ ‖(1 : ℝ)‖ₑ := enorm_le_iff_norm_le.mpr (by simpa)
        simpa using ENNReal.rpow_le_rpow he hpos.le)
      (by simp) (by
        filter_upwards [hz] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [hx] with k hk
        simp [hk, ENNReal.zero_rpow_of_pos hpos])
    simpa using hd
  have he : Tendsto (fun k => eLpNorm (g k) p μ) atTop (𝓝 0) := by
    simp_rw [fun k => eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ht (hm k).aestronglyMeasurable]
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpos)] using
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Lp.norm_toLp]
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

theorem lpObstruction {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (q : Rule n) {a b : ℝ} (h : onInterval μ q a b)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (ht : p ≠ ∞)
    (hw : ∃ i, (∑ j : Fin n, if q.node j = q.node i then q.weight j else 0) ≠ 0) :
    ¬ ∃ L : Lp ℝ p μ →L[ℝ] ℝ, ∀ f : C(Set.Icc a b, ℝ),
      ∀ hf : MemLp (representative h.1 f) p μ,
        L (hf.toLp _) = evaluate q (representative h.1 f) := by
  obtain ⟨i, hi⟩ := hw
  rintro ⟨L, hL⟩
  let f : ℕ → C(Set.Icc a b, ℝ) := fun k =>
    ⟨fun x => max (1 - (k : ℝ) * |x.val - q.node i|) 0, by fun_prop⟩
  let g := fun k => representative h.1 (f k)
  have hc (k) : Continuous (g k) := (ContinuousMap.IccExtend h.1.le (f k)).continuous
  have hg (k) {x} (hx : x ∈ Set.Icc a b) :
      g k x = max (1 - (k : ℝ) * |x - q.node i|) 0 :=
    representative_of_mem h.1 (f k) hx
  have hoff {x} (hx : x ∈ Set.Icc a b) (hne : x ≠ q.node i) :
      ∀ᶠ k in atTop, g k x = 0 := by
    have htend := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      (abs_pos.mpr (sub_ne_zero.mpr hne))
    filter_upwards [htend.eventually (eventually_ge_atTop 1)] with k hk
    rw [hg k hx, max_eq_right (sub_nonpos.mpr hk)]
  have ha : ∀ᵐ x ∂μ, x ∈ Set.Icc a b :=
    Filter.mem_of_superset Measure.support_mem_ae h.2.1
  have hb (k) : ∀ᵐ x ∂μ, ‖g k x‖ ≤ 1 := by
    filter_upwards [ha] with x hx
    rw [hg k hx, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))) zero_le_one
  have hm (k) : MemLp (g k) p μ :=
    MemLp.of_bound (hc k).aestronglyMeasurable 1 (hb k)
  have hz : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, g k x = 0 := by
    filter_upwards [ha, μ.ae_ne (q.node i)] with x hx hn using hoff hx hn
  have hlim := L.continuous.continuousAt.tendsto.comp (vanishing_tents ht g hc hb hz hm)
  rw [map_zero] at hlim
  apply hi
  refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
  have hall : ∀ᶠ k in atTop, ∀ j, q.weight j * g k (q.node j) =
      if q.node j = q.node i then q.weight j else 0 := by
    rw [eventually_all]
    intro j
    by_cases hj : q.node j = q.node i
    · exact Eventually.of_forall fun k => by simp [hg k (h.2.2 i), hj]
    filter_upwards [hoff (h.2.2 j) hj] with k hk
    simp [hk, hj]
  filter_upwards [hall] with k hk
  change L ((hm k).toLp _) = _
  rw [hL (f k) (hm k)]
  exact Finset.sum_congr rfl fun j _ => hk j

end JointExpansions.AN13.Quadrature
