import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBoundedApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory Filter Set Topology

namespace A056.Transport

variable {X : Type*} [MeasurableSpace X]
  (σ : Measure X) [IsFiniteMeasure σ] {a b : ℝ}

private lemma compInt {f : X → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc a b)
    {Φ : ℝ → ℝ} (hc : ContinuousOn Φ (Icc a b)) :
    Integrable (fun x => Φ (f x)) σ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : Measurable (fun x => Φ (f x)) :=
    hc.domRestrict.measurable.comp (hf.subtype_mk (h := hr))
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => hC _ (hr x))

private lemma intervalInt {f : X → ℝ} (hf : Measurable f) (hr : ∀ x, f x ∈ Icc a b) :
    Integrable f σ :=
  compInt σ hf hr continuousOn_id

lemma tendsto_integral_comp_Icc {f : X → ℝ} (hf : Measurable f)
    (hr : ∀ x, f x ∈ Icc a b) {g : ℕ → X → ℝ} (hg : ∀ n, Measurable (g n))
    (hs : ∀ n x, g n x ∈ Icc a b)
    (ht : Tendsto (fun n => ∫ x, |f x - g n x| ∂σ) atTop (𝓝 0))
    (Φ : ℝ → ℝ) (hc : ContinuousOn Φ (Icc a b)) :
    Tendsto (fun n => ∫ x, Φ (g n x) ∂σ) atTop (𝓝 (∫ x, Φ (f x) ∂σ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hsmall⟩ := exists_pos_mul_lt hε (σ.real univ)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) η hη
  let K := (|C| + |C|) / δ
  have hK : 0 ≤ K := div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hδ.le
  have bound (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
      |Φ v - Φ u| ≤ η + K * |u - v| := by
    rcases lt_or_ge (dist u v) δ with h | h
    · rw [← Real.dist_eq, dist_comm]
      exact (hmod u hu v hv h).le.trans (le_add_of_nonneg_right
        (mul_nonneg hK (abs_nonneg _)))
    · rw [Real.dist_eq] at h
      rw [← Real.norm_eq_abs]
      apply (norm_sub_le _ _).trans
      apply (add_le_add ((hC v hv).trans (le_abs_self C))
        ((hC u hu).trans (le_abs_self C))).trans
      apply le_add_of_nonneg_of_le hη.le
      exact (div_mul_cancel₀ (|C| + |C|) hδ.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left h hK)
  have lim := (ht.const_mul K).const_add (σ.real univ * η)
  rw [mul_zero, add_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds hsmall)] with n hn
  have hi : Integrable (fun x => |f x - g n x|) σ := ((intervalInt σ hf hr).sub (intervalInt σ (hg n) (hs n))).abs
  have hu := compInt σ (hg n) (hs n) hc
  have hv := compInt σ hf hr hc
  rw [Real.dist_eq, ← integral_sub hu hv]
  apply lt_of_le_of_lt abs_integral_le_integral_abs
  refine lt_of_le_of_lt ?_ hn
  have hle := integral_mono (hu.sub hv).abs
    ((integrable_const η).add (hi.const_mul K)) (fun x => bound _ _ (hr x) (hs n x))
  simp only [Pi.add_apply, Pi.sub_apply] at hle
  rw [integral_add (integrable_const η) (hi.const_mul K), integral_const,
    smul_eq_mul, integral_const_mul] at hle
  exact hle

private lemma clip_le {u : ℝ} (hu : u ∈ Icc a b) (v : ℝ) :
    |u - max a (min v b)| ≤ |u - v| := by
  rcases le_total v a with h | h
  · rw [max_eq_left ((min_le_left _ _).trans h), abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact (sub_le_sub_left h u).trans (le_abs_self _)
  rw [max_eq_right (le_min h (hu.1.trans hu.2))]
  rcases le_total v b with hv | hv
  · rw [min_eq_left hv]
  rw [min_eq_right hv, abs_sub_comm u b, abs_sub_comm u v,
    abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact (sub_le_sub hv (le_refl u)).trans (le_abs_self _)

theorem boundedApprox {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (σ : Measure X) [IsFiniteMeasure σ]
    {a b : ℝ} (hab : a ≤ b) (f : X → ℝ) (hf : Measurable f)
    (hr : ∀ x, f x ∈ Icc a b) :
    ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, g n x ∈ Icc a b) ∧
      Tendsto (fun n => ∫ x, |f x - g n x| ∂σ) atTop (𝓝 0) ∧
      ∀ Φ : ℝ → ℝ, ContinuousOn Φ (Icc a b) →
        Tendsto (fun n => ∫ x, Φ (g n x) ∂σ) atTop (𝓝 (∫ x, Φ (f x) ∂σ)) := by
  have hi := intervalInt σ hf hr
  choose u hu hui using fun n : ℕ =>
    hi.exists_boundedContinuous_integral_sub_le (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)
  let g := fun n x => max a (min (u n x) b)
  have hg (n) : Continuous (g n) :=
    continuous_const.max ((u n).continuous.min continuous_const)
  have hs (n x) : g n x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have ht : Tendsto (fun n => ∫ x, |f x - g n x| ∂σ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => integral_nonneg fun x => abs_nonneg _) ?_
    intro n
    refine le_trans ?_ (hu n)
    refine integral_mono (hi.sub (intervalInt σ (hg n).measurable (hs n))).abs
      (hi.sub (hui n)).norm ?_
    intro x
    simpa only [Real.norm_eq_abs] using clip_le (hr x) (u n x)
  exact ⟨g, hg, hs, ht, tendsto_integral_comp_Icc σ hf hr (fun n => (hg n).measurable) hs ht⟩

end A056.Transport
