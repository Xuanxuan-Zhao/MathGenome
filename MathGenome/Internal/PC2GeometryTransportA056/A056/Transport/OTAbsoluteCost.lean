import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTAbsoluteCost
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuantileLaw
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set A056.OT
open scoped symmDiff
noncomputable section
namespace A056.Transport
attribute [local instance] uniform01_probability

private def crossing (z : ℝ × ℝ) (t : ℝ) : ℝ :=
  (Ico (min z.1 z.2) (max z.1 z.2)).indicator 1 t

private lemma length_crossing (z : ℝ × ℝ) :
    (∫ t, crossing z t) = |z.1 - z.2| := by
  unfold crossing
  rw [integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
    max_sub_min_eq_abs, max_eq_left (abs_nonneg _), abs_sub_comm]

private lemma crossing_integrable (ρ : Measure (ℝ × ℝ))
    (h : Integrable (fun z => |z.1 - z.2|) ρ) :
    Integrable (Function.uncurry crossing) (ρ.prod volume) := by
  have hm : Measurable (Function.uncurry crossing) := by
    let S := {w : (ℝ × ℝ) × ℝ | min w.1.1 w.1.2 ≤ w.2 ∧ w.2 < max w.1.1 w.1.2}
    have hs : MeasurableSet S :=
      (measurableSet_le (measurable_fst.fst.min measurable_fst.snd) measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_fst.fst.max measurable_fst.snd))
    exact (measurable_const (a := (1 : ℝ))).indicator hs
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro z
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (C := (1 : ℝ)) (s := Ico (min z.1 z.2) (max z.1 z.2)) (μ := volume) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
  · have hn (z : ℝ × ℝ) (t : ℝ) : ‖crossing z t‖ = crossing z t := by
      simp only [crossing, Set.indicator, Pi.one_apply]
      split <;> simp
    simpa only [Function.uncurry_apply_pair, hn, length_crossing] using h

private lemma slice (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (t : ℝ) :
    (∫ z, crossing z t ∂ρ) =
      ρ.real (Prod.fst ⁻¹' Iic t) + ρ.real (Prod.snd ⁻¹' Iic t) -
        2 * ρ.real (Iic t ×ˢ Iic t) := by
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic t
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic t
  have ha : MeasurableSet A := measurable_fst measurableSet_Iic
  have hb : MeasurableSet B := measurable_snd measurableSet_Iic
  have he : (fun z => crossing z t) = (A ∆ B).indicator (1 : ℝ × ℝ → ℝ) := by
    funext z
    have hi : t ∈ Ico (min z.1 z.2) (max z.1 z.2) ↔ z ∈ A ∆ B := by
      simp only [A, B, mem_Ico, min_le_iff, lt_max_iff, Set.mem_symmDiff,
        mem_preimage, mem_Iic, not_le]
      grind
    simp only [crossing, indicator, Pi.one_apply]
    split_ifs <;> grind
  rw [he, integral_indicator_one (ha.symmDiff hb), measureReal_symmDiff_eq ha hb]
  change _ = ρ.real A + ρ.real B - 2 * ρ.real (A ∩ B)
  have h₁ := measureReal_inter_add_sdiff (μ := ρ) (s := A) hb
  have h₂ := measureReal_inter_add_sdiff (μ := ρ) (s := B) ha
  rw [inter_comm B A] at h₂
  linarith

variable {μ ν : ProbabilityMeasure ℝ} {π : ProbabilityMeasure (ℝ × ℝ)}

private lemma layers (hm : HasFiniteMoment 1 μ) (hn : HasFiniteMoment 1 ν)
    (hp : π ∈ couplings μ ν) :
    let ρ := (π : Measure (ℝ × ℝ))
    let f := fun t => cdf μ t + cdf ν t - 2 * ρ.real (Iic t ×ˢ Iic t)
    Integrable f volume ∧ (∫ z, |z.1 - z.2| ∂ρ) = ∫ t, f t := by
  let ρ := (π : Measure (ℝ × ℝ))
  have hi : Integrable (fun z => |z.1 - z.2|) ρ := by
    simpa only [Real.rpow_one] using realCouplingMoment le_rfl hm hn hp
  have hc := crossing_integrable ρ hi
  have e₁ : ρ.map Prod.fst = μ := by
    rw [← hp.1, ProbabilityMeasure.toMeasure_map]
  have e₂ : ρ.map Prod.snd = ν := by
    rw [← hp.2, ProbabilityMeasure.toMeasure_map]
  have es (t : ℝ) : (∫ z, crossing z t ∂ρ) =
      cdf μ t + cdf ν t - 2 * ρ.real (Iic t ×ˢ Iic t) := by
    rw [slice, cdf, cdf, ← e₁, ← e₂]
    simp only [Measure.real, Measure.map_apply measurable_fst measurableSet_Iic,
      Measure.map_apply measurable_snd measurableSet_Iic]
  constructor
  · simpa only [Function.uncurry_apply_pair, es] using hc.integral_prod_right
  · simpa only [length_crossing, es] using integral_integral_swap (f := crossing) hc

theorem absoluteCost_attained : AbsoluteCostSpec.attained := by
  unfold AbsoluteCostSpec.attained
  intro μ ν hm hn
  let π : ProbabilityMeasure (ℝ × ℝ) :=
    ProbabilityMeasure.map (⟨uniform01, uniform01_probability⟩ : ProbabilityMeasure ℝ)
      (fun u => (quantile μ u, quantile ν u))
  have he : (π : Measure (ℝ × ℝ)) =
      uniform01.map (fun u => (quantile μ u, quantile ν u)) :=
    ProbabilityMeasure.toMeasure_map _
  have hp : π ∈ couplings μ ν := by
    constructor <;> apply ProbabilityMeasure.toMeasure_injective <;>
      rw [ProbabilityMeasure.toMeasure_map, he]
    · exact (quantile_marginals μ ν).1
    · exact (quantile_marginals μ ν).2
  have h := layers hm hn hp
  dsimp only at h
  have eq (t : ℝ) : cdf μ t + cdf ν t -
      2 * (π : Measure (ℝ × ℝ)).real (Iic t ×ˢ Iic t) = |cdf μ t - cdf ν t| := by
    rw [Measure.real, he, quantile_joint_cdf, ENNReal.toReal_ofReal
      (le_min (show 0 ≤ cdf μ t from measureReal_nonneg)
        (show 0 ≤ cdf ν t from measureReal_nonneg))]
    rcases le_total (cdf μ t) (cdf ν t) with h' | h'
    · rw [min_eq_left h', abs_of_nonpos (sub_nonpos.mpr h')]; ring
    · rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]; ring
  simp only [eq] at h
  rw [← he]
  exact h

theorem absoluteCost_lower : AbsoluteCostSpec.lower := by
  unfold AbsoluteCostSpec.lower
  intro μ ν hm hn π hp
  obtain ⟨hi, he⟩ := layers hm hn hp
  rw [he]
  apply integral_mono (absoluteCost_attained hm hn).1 hi
  intro t
  let ρ := (π : Measure (ℝ × ℝ))
  have h₁ : ρ.real (Iic t ×ˢ Iic t) ≤ cdf μ t := by
    rw [cdf, ← hp.1, ProbabilityMeasure.toMeasure_map, Measure.real, Measure.real,
      Measure.map_apply measurable_fst measurableSet_Iic]
    exact measureReal_mono (μ := ρ) (fun _ hz => hz.1)
  have h₂ : ρ.real (Iic t ×ˢ Iic t) ≤ cdf ν t := by
    rw [cdf, ← hp.2, ProbabilityMeasure.toMeasure_map, Measure.real, Measure.real,
      Measure.map_apply measurable_snd measurableSet_Iic]
    exact measureReal_mono (μ := ρ) (fun _ hz => hz.2)
  change |cdf μ t - cdf ν t| ≤ cdf μ t + cdf ν t - 2 * ρ.real (Iic t ×ˢ Iic t)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end A056.Transport
