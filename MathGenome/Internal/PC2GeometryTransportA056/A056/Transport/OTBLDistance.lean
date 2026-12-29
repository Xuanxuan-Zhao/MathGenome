import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTBLDistance
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_02
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Filter Topology
noncomputable section
namespace A056.OT
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

abbrev boundedLipschitzDistance (μ ν : ProbabilityMeasure X) := blDist μ ν

private abbrev Test (X : Type*) [MetricSpace X] :=
  {f : X → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f}

private instance : Nonempty (Test X) :=
  ⟨⟨fun _ => 0, by simp, LipschitzWith.of_dist_le_mul fun x y => by simp [dist_nonneg]⟩⟩

private lemma test_le (μ ν : ProbabilityMeasure X) (f : Test X) :
    |(∫ x, f.val x ∂(μ : Measure X)) - ∫ x, f.val x ∂(ν : Measure X)| ≤ blDist μ ν := by
  unfold blDist
  apply le_ciSup _ f
  refine ⟨2, ?_⟩
  rintro _ ⟨g, rfl⟩
  have h (ρ : ProbabilityMeasure X) : |∫ x, g.val x ∂(ρ : Measure X)| ≤ 1 := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := (ρ : Measure X)) (f := g.val) (C := 1)
      (Eventually.of_forall fun x => by simpa using g.property.1 x)
  exact (abs_sub _ _).trans ((add_le_add (h μ) (h ν)).trans (by norm_num))

lemma blDist_nonneg (μ ν : ProbabilityMeasure X) : 0 ≤ blDist μ ν :=
  (abs_nonneg _).trans (test_le μ ν (Classical.arbitrary (Test X)))

lemma blDist_self (μ : ProbabilityMeasure X) : blDist μ μ = 0 := by
  refine le_antisymm (ciSup_le fun f => ?_) (blDist_nonneg _ _)
  simp

lemma blDist_comm (μ ν : ProbabilityMeasure X) : blDist μ ν = blDist ν μ := by
  unfold blDist
  exact iSup_congr fun _ => abs_sub_comm _ _

lemma blDist_triangle (μ ν ρ : ProbabilityMeasure X) :
    blDist μ ρ ≤ blDist μ ν + blDist ν ρ :=
  ciSup_le fun f => (abs_sub_le _ _ _).trans (add_le_add (test_le μ ν f) (test_le ν ρ f))

variable [BorelSpace X] [TopologicalSpace.SeparableSpace X]

private lemma plan_bound {μ ν : ProbabilityMeasure X} {π : ProbabilityMeasure (X × X)}
    (h : π ∈ couplings μ ν) {g : X × X → ℝ} (hg : Integrable g (π : Measure (X × X)))
    (hb : ∀ (f : Test X) (z : X × X), |f.val z.1 - f.val z.2| ≤ g z) :
    blDist μ ν ≤ ∫ z, g z ∂(π : Measure (X × X)) := by
  apply ciSup_le
  intro f
  have hi (p : X × X → X) (hp : Measurable p) :
      Integrable (fun z => f.val (p z)) (π : Measure (X × X)) :=
    (integrable_const (1 : ℝ)).mono'
      ((f.property.2.continuous.measurable.comp hp).aestronglyMeasurable)
      (Eventually.of_forall fun z => by simpa using f.property.1 (p z))
  have hm := f.property.2.continuous.measurable
  have h₁ := hi _ measurable_fst
  have h₂ := hi _ measurable_snd
  rw [← h.1, ← h.2, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    MeasureTheory.integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    MeasureTheory.integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable, ← integral_sub h₁ h₂]
  exact abs_integral_le_integral_abs.trans (integral_mono (h₁.sub h₂).abs hg (hb f))

theorem bl_le_wp_two : Spec.bl_le_wp_two := by
  unfold Spec.bl_le_wp_two
  intro X _ _ _ _ _ _ μ ν
  obtain ⟨π, h, he⟩ := wp_attained μ ν
  have hi := couplingMoment (p := 2) (by norm_num) μ.2 ν.2 h
  have hd : Integrable (fun z => dist z.1 z.2) (π : Measure (X × X)) := by
    simpa using couplingMoment (p := 1) le_rfl
      (lowerMoment le_rfl (by norm_num) μ.2) (lowerMoment le_rfl (by norm_num) ν.2) h
  refine (plan_bound h hd (fun f z => ?_)).trans ?_
  · simpa [Real.dist_eq] using f.property.2.dist_le_mul z.1 z.2
  rw [← he, ← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  have hj := (convexOn_rpow (p := 2) (by norm_num)).map_integral_le
    (by fun_prop) isClosed_Ici (Eventually.of_forall fun z => dist_nonneg) hd hi
  simpa [Real.rpow_two] using hj

variable [Nonempty X]

lemma narrow_of_bl {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X}
    (h : Tendsto (fun j => blDist (ν j) μ) atTop (𝓝 0)) : Tendsto ν atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  let o := Classical.arbitrary X
  let D : ℝ := max 1 (max (C + |f o|) (L : ℝ))
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hc : C + |f o| ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hl : (L : ℝ) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hf : LipschitzWith 1 (fun x => f x / D) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd]
    simp only [NNReal.coe_one, one_mul]
    rw [div_le_iff₀ hd, mul_comm, ← Real.dist_eq]
    exact (hL.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hl dist_nonneg)
  have hb (x) : |f x / D| ≤ 1 := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
    have hx := hC x o
    rw [Real.dist_eq] at hx
    have ht := abs_sub_le (f x) (f o) 0
    simp only [sub_zero] at ht
    exact ht.trans ((add_le_add hx le_rfl).trans hc)
  have ht : Tendsto (fun j => ∫ x, f x / D ∂(ν j : Measure X)) atTop
      (𝓝 (∫ x, f x / D ∂(μ : Measure X))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => dist_nonneg) (fun j => ?_)
    rw [Real.dist_eq]
    exact test_le (ν j) μ ⟨_, hb, hf⟩
  simpa only [integral_div, div_mul_cancel₀ _ hd.ne'] using ht.mul_const D

lemma bl_of_narrow [CompleteSpace X] {μ : ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure X}
    (h : Tendsto ν atTop (𝓝 μ)) : Tendsto (fun j => blDist (ν j) μ) atTop (𝓝 0) := by
  obtain ⟨π, hp, ht⟩ := weakPairing h
  have hu := ht.const_mul (2 : ℝ)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j => blDist_nonneg _ _) (fun j => ?_)
  rw [← integral_const_mul]
  have hi : Integrable (fun z : X × X => min 1 (dist z.1 z.2)) (π j : Measure (X × X)) := by
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · exact (measurable_const.min (measurable_fst.dist measurable_snd)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)]
      exact min_le_left _ _
  apply plan_bound (hp j) (hi.const_mul 2)
  intro f z
  have hl : |f.val z.1 - f.val z.2| ≤ dist z.1 z.2 := by
    simpa [Real.dist_eq] using f.property.2.dist_le_mul z.1 z.2
  have hb := (abs_sub (f.val z.1) (f.val z.2)).trans
    (add_le_add (f.property.1 z.1) (f.property.1 z.2))
  change _ ≤ 2 * min 1 (dist z.1 z.2)
  rcases le_total 1 (dist z.1 z.2) with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; linarith [dist_nonneg (x := z.1) (y := z.2)]

lemma blDist_separates {μ ν : ProbabilityMeasure X} (h : blDist μ ν = 0) : μ = ν := by
  have ht : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) :=
    narrow_of_bl (by simp only [h]; exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds ht

instance blMetric : MetricSpace (BLProb X) where
  dist μ ν := blDist (blEquiv X μ) (blEquiv X ν)
  dist_self _ := blDist_self _
  dist_comm _ _ := blDist_comm _ _
  dist_triangle _ _ _ := blDist_triangle _ _ _
  eq_of_dist_eq_zero h := (blEquiv X).injective (blDist_separates h)

theorem blMetrizes : Spec.blMetrizes := by
  unfold Spec.blMetrizes
  intro X _ _ _ _ _ _
  refine ⟨blMetric, fun _ _ => rfl, continuous_iff_seqContinuous.mpr ?_,
    continuous_iff_seqContinuous.mpr ?_⟩
  · intro ν μ h
    exact narrow_of_bl (tendsto_iff_dist_tendsto_zero.mp h)
  · intro ν μ h
    exact tendsto_iff_dist_tendsto_zero.mpr (bl_of_narrow h)

end A056.OT
