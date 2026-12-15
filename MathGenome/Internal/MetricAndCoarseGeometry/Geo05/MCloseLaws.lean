import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCouplings
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Close couplings preserve narrow convergence on a compact metric space. -/

open Filter MeasureTheory
open scoped ENNReal Topology

universe u v

namespace Geo05

section CompactBase

variable {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]

/-- If each positive distance tail tends to zero, continuous real tests have
asymptotically equal integrals against the two marginals. -/
theorem integral_sub_tendsto_zero_of_couplings
    (μ ν : ℕ → ProbabilityMeasure Z) (π : ℕ → ProbabilityMeasure (Z × Z))
    (hπ : ∀ j, π j ∈ couplings (μ j) (ν j))
    (htail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => (π j).toMeasure {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0))
    (φ : Z → ℝ) (hφ : Continuous φ) :
    Tendsto (fun j => (∫ z, φ z ∂(μ j).toMeasure) - (∫ z, φ z ∂(ν j).toMeasure))
      atTop (𝓝 0) := by
  let b := BoundedContinuousFunction.mkOfCompact (⟨φ, hφ⟩ : C(Z, ℝ))
  let D : Z × Z → ℝ := fun z => φ z.1 - φ z.2
  have h₁ : Continuous fun z : Z × Z => φ z.1 := hφ.comp continuous_fst
  have h₂ : Continuous fun z : Z × Z => φ z.2 := hφ.comp continuous_snd
  have hD : Continuous D := h₁.sub h₂
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε, hε, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hφ)
      (η / 2) (half_pos hη)
  let T : Set (Z × Z) := {z | ε ≤ dist z.1 z.2}
  have hT : MeasurableSet T :=
    measurableSet_le measurable_const (continuous_fst.dist continuous_snd).measurable
  have hreal : Tendsto (fun j => (π j).toMeasure.real T) atTop (𝓝 0) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp (htail ε hε)
  have hmul : Tendsto (fun j => (π j).toMeasure.real T * (2 * ‖b‖)) atTop (𝓝 0) := by
    simpa using hreal.mul_const (2 * ‖b‖)
  filter_upwards [(tendsto_order.1 hmul).2 _ (half_pos hη)] with j hj
  let p := (π j).toMeasure
  obtain ⟨hfst, hsnd⟩ := hπ j
  have e₁ : (∫ z, φ z ∂(μ j).toMeasure) = ∫ z, φ z.1 ∂p := by
    rw [← hfst, ProbabilityMeasure.toMeasure_map]
    exact integral_map measurable_fst.aemeasurable hφ.measurable.aestronglyMeasurable
  have e₂ : (∫ z, φ z ∂(ν j).toMeasure) = ∫ z, φ z.2 ∂p := by
    rw [← hsnd, ProbabilityMeasure.toMeasure_map]
    exact integral_map measurable_snd.aemeasurable hφ.measurable.aestronglyMeasurable
  have i₁ : Integrable (fun z => φ z.1) p :=
    h₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₂ : Integrable (fun z => φ z.2) p :=
    h₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let tailBound : Z × Z → ℝ := T.indicator (fun _ => 2 * ‖b‖)
  have itail : Integrable tailBound p := (integrable_const _).indicator hT
  have hbound (z : Z × Z) : ‖D z‖ ≤ η / 2 + tailBound z := by
    by_cases hz : z ∈ T
    · have hglobal : ‖D z‖ ≤ 2 * ‖b‖ := by
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact b.dist_le_two_norm z.1 z.2
      rw [show tailBound z = 2 * ‖b‖ from Set.indicator_of_mem hz _]
      exact hglobal.trans (le_add_of_nonneg_left (half_pos hη).le)
    · have hsmall : ‖D z‖ < η / 2 := by
        have hz' : dist z.1 z.2 < ε := lt_of_not_ge hz
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact hclose hz'
      rw [show tailBound z = 0 from Set.indicator_of_notMem hz _, add_zero]
      exact hsmall.le
  have hsplit : ∫ z, (η / 2 + tailBound z) ∂p = η / 2 + p.real T * (2 * ‖b‖) := by
    rw [integral_add (integrable_const _) itail, integral_const, integral_indicator_const _ hT]
    simp [Measure.real, smul_eq_mul, p]
  rw [e₁, e₂, ← integral_sub i₁ i₂, Real.dist_eq, sub_zero]
  calc
    |∫ z, D z ∂p| ≤ ∫ z, ‖D z‖ ∂p := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := p) D
    _ ≤ ∫ z, (η / 2 + tailBound z) ∂p :=
      integral_mono (hD.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((integrable_const _).add itail) hbound
    _ = η / 2 + p.real T * (2 * ‖b‖) := hsplit
    _ < η := by
      simpa only [add_halves] using add_lt_add_right hj (η / 2)

/-- Close couplings transfer narrow convergence in either direction. -/
theorem tendsto_iff_of_close_couplings
    (μ ν : ℕ → ProbabilityMeasure Z) (π : ℕ → ProbabilityMeasure (Z × Z))
    (hπ : ∀ j, π j ∈ couplings (μ j) (ν j))
    (htail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => (π j).toMeasure {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0))
    (ρ : ProbabilityMeasure Z) :
    Tendsto μ atTop (𝓝 ρ) ↔ Tendsto ν atTop (𝓝 ρ) := by
  simp only [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h φ
    have hd := integral_sub_tendsto_zero_of_couplings μ ν π hπ htail φ φ.continuous
    simpa only [sub_zero, sub_sub_cancel] using (h φ).sub hd
  · intro h φ
    have hd := integral_sub_tendsto_zero_of_couplings μ ν π hπ htail φ φ.continuous
    simpa only [zero_add, sub_add_cancel] using hd.add (h φ)

end CompactBase

/-- Pushing a probability forward by a pair of measurable maps couples their laws. -/
theorem graphCoupling_mem {Z : Type u} [MeasurableSpace Z]
    {S : Type v} [MeasurableSpace S] (m : ProbabilityMeasure S)
    (f g : S → Z) (hf : Measurable f) (hg : Measurable g) :
    m.map (fun x => (f x, g x)) ∈ couplings (m.map f) (m.map g) := by
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_fst (hf.prodMk hg)
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_snd (hf.prodMk hg)

section GraphLaws

variable {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
variable {S : ℕ → Type v} [∀ j, MeasurableSpace (S j)]

private theorem graph_tails_tendsto_zero
    (m : ∀ j, ProbabilityMeasure (S j)) (f g : ∀ j, S j → Z)
    (δ : ℕ → ℝ) (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (hδ : Tendsto δ atTop (𝓝 0)) (hdist : ∀ j x, dist (f j x) (g j x) ≤ δ j)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => ((m j).map (fun x => (f j x, g j x))).toMeasure
      {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_order.1 hδ).2 ε hε] with j hj
  have hT : MeasurableSet {z : Z × Z | ε ≤ dist z.1 z.2} :=
    measurableSet_le measurable_const (continuous_fst.dist continuous_snd).measurable
  rw [ProbabilityMeasure.map_apply' _ ((hf j).prodMk (hg j)).aemeasurable hT]
  have hempty : (fun x => (f j x, g j x)) ⁻¹' {z | ε ≤ dist z.1 z.2} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    exact (not_le_of_gt hj) ((show ε ≤ dist (f j x) (g j x) from hx).trans (hdist j x))
  rw [hempty, measure_empty]


/-- Uniformly close measurable maps give asymptotically equal test integrals. -/
theorem integral_sub_tendsto_zero_of_graph_couplings
    (m : ∀ j, ProbabilityMeasure (S j)) (f g : ∀ j, S j → Z)
    (δ : ℕ → ℝ) (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (hδ : Tendsto δ atTop (𝓝 0)) (hdist : ∀ j x, dist (f j x) (g j x) ≤ δ j)
    (φ : Z → ℝ) (hφ : Continuous φ) :
    Tendsto (fun j =>
      (∫ z, φ z ∂((m j).map (f j)).toMeasure) -
      (∫ z, φ z ∂((m j).map (g j)).toMeasure)) atTop (𝓝 0) :=
  integral_sub_tendsto_zero_of_couplings _ _ _
    (fun j => graphCoupling_mem (m j) (f j) (g j) (hf j) (hg j))
    (graph_tails_tendsto_zero m f g δ hf hg hδ hdist) φ hφ

/-- Uniformly close measurable maps transfer narrow convergence of their laws. -/
theorem tendsto_iff_of_close_maps
    (m : ∀ j, ProbabilityMeasure (S j)) (f g : ∀ j, S j → Z)
    (δ : ℕ → ℝ) (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j))
    (hδ : Tendsto δ atTop (𝓝 0)) (hdist : ∀ j x, dist (f j x) (g j x) ≤ δ j)
    (ρ : ProbabilityMeasure Z) :
    Tendsto (fun j => (m j).map (f j)) atTop (𝓝 ρ) ↔
      Tendsto (fun j => (m j).map (g j)) atTop (𝓝 ρ) :=
  tendsto_iff_of_close_couplings _ _ _
    (fun j => graphCoupling_mem (m j) (f j) (g j) (hf j) (hg j))
    (graph_tails_tendsto_zero m f g δ hf hg hδ hdist) ρ

end GraphLaws

end Geo05
