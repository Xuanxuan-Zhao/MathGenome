import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanRecovery
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_02
import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Filter Topology
namespace A056.OT

private lemma project {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {γ : ProbabilityMeasure A} {p : ProbabilityMeasure B}
    {f : A → B} (hf : Measurable f) (h : γ.map f = p) {g : B → C} (hg : Measurable g) :
    γ.map (g ∘ f) = p.map g := by
  subst p
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

variable {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]

open scoped NNReal

omit [CompleteSpace X] [CompleteSpace Y] [Nonempty X] [Nonempty Y] in
private lemma estimate (γ : ProbabilityMeasure (X × X × Y))
    (f : Y × X → ℝ) {C : ℝ} (hc : ∀ a b, dist (f a) (f b) ≤ C)
    {L : ℝ≥0} (hl : LipschitzWith L f) :
    dist (∫ t, f (t.2.2, t.1) ∂γ.toMeasure)
      (∫ t, f (t.2.2, t.2.1) ∂γ.toMeasure) ≤
    max C (L : ℝ) * ∫ t, min 1 (dist t.1 t.2.1) ∂γ.toMeasure := by
  let K := max C (L : ℝ)
  have hi (g : X × X × Y → Y × X) (hg : Continuous g) :
      Integrable (fun t => f (g t)) γ.toMeasure := by
    let F : BoundedContinuousFunction (X × X × Y) ℝ :=
      { toFun := fun t => f (g t)
        continuous_toFun := hl.continuous.comp hg
        map_bounded' := ⟨C, fun a b => hc _ _⟩ }
    exact F.integrable _
  have ha := hi (fun t => (t.2.2, t.1)) (by fun_prop)
  have hb := hi (fun t => (t.2.2, t.2.1)) (by fun_prop)
  have hd : Integrable (fun t => min 1 (dist t.1 t.2.1)) γ.toMeasure := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
    exact ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _
  rw [dist_eq_norm, ← integral_sub ha hb, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (ha.sub hb).norm (hd.const_mul K) ?_)
  intro t
  change ‖f (t.2.2, t.1) - f (t.2.2, t.2.1)‖ ≤ K * min 1 (dist t.1 t.2.1)
  rw [← dist_eq_norm]
  rcases le_total 1 (dist t.1 t.2.1) with h|h
  · rw [min_eq_left h, mul_one]
    exact (hc _ _).trans (le_max_left _ _)
  · rw [min_eq_right h]
    refine (hl.dist_le_mul _ _).trans ?_
    simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Replace the first marginal while keeping the varying second marginal,
then put that second coordinate first for the next application. -/
private lemma changeFirst {μ : ProbabilityMeasure X} {m : ℕ → ProbabilityMeasure X}
    {n : ℕ → ProbabilityMeasure Y} {π : ProbabilityMeasure (X × Y)}
    {q : ℕ → ProbabilityMeasure (X × Y)}
    (hm : Tendsto m atTop (𝓝 μ)) (hq : ∀ j, q j ∈ couplings μ (n j))
    (ht : Tendsto q atTop (𝓝 π)) :
    ∃ p : ℕ → ProbabilityMeasure (Y × X),
      (∀ j, p j ∈ couplings (n j) (m j)) ∧ Tendsto p atTop (𝓝 (π.map Prod.swap)) := by
  obtain ⟨β, hβ, hd⟩ := weakPairing hm
  choose γ h₁ h₂ _ using fun j => exists_glued_triple (hβ j) (hq j)
  let r : X × X × Y → Y × X := fun t => (t.2.2, t.1)
  have hr : Measurable r := by unfold r; fun_prop
  refine ⟨fun j => (γ j).map r, fun j => ?_, ?_⟩
  · constructor
    · exact (project hr rfl measurable_fst).symm.trans
        ((project measurable_snd (h₂ j) measurable_snd).trans (hq j).2)
    · exact (project hr rfl measurable_snd).symm.trans
        ((project (by fun_prop) (h₁ j) measurable_fst).trans (hβ j).1)
  have hs := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q π ht continuous_swap
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hc⟩ ⟨L, hl⟩
  have ht' := tendsto_iff_forall_lipschitz_integral_tendsto.mp hs f ⟨C, hc⟩ ⟨L, hl⟩
  have hzero : Tendsto (fun j =>
      (∫ z, f z ∂((γ j).map r).toMeasure) -
      (∫ z, f z ∂((q j).map Prod.swap).toMeasure)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hu := hd.const_mul (max C (L : ℝ))
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => dist_nonneg) ?_
    intro j
    dsimp only
    rw [dist_zero_right, ← dist_eq_norm, ← project measurable_snd (h₂ j) measurable_swap,
      ← h₁ j]
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [integral_map hr.aemeasurable hl.continuous.aestronglyMeasurable,
      integral_map (measurable_swap.comp measurable_snd).aemeasurable
        hl.continuous.aestronglyMeasurable,
      integral_map (by fun_prop) (by fun_prop)]
    exact estimate (γ j) f hc hl
  simpa only [sub_add_cancel, zero_add] using hzero.add ht'

theorem planRecovery
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {m : ℕ → ProbabilityMeasure X} {n : ℕ → ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)}
    (hm : Tendsto m atTop (𝓝 μ)) (hn : Tendsto n atTop (𝓝 ν))
    (hπ : π ∈ couplings μ ν) :
    ∃ p : ℕ → ProbabilityMeasure (X × Y),
      (∀ j, p j ∈ couplings (m j) (n j)) ∧ Tendsto p atTop (𝓝 π) := by
  obtain ⟨q, hq, ht⟩ := changeFirst (q := fun _ => π) (n := fun _ => ν)
    hm (fun _ => hπ) (tendsto_const_nhds (x := π))
  have he : (π.map Prod.swap).map Prod.swap = π := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_swap measurable_swap]
    exact Measure.map_id
  simpa only [he] using changeFirst hn hq ht

end A056.OT
