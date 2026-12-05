import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.DirichletSums
import MathGenome.Internal.FourierSobolev.P102.Periodic.DirichletJordan
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Localization, Dirichlet–Jordan and the separate Dini test in period-one coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem partialSum_localization (f g : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) (hg : Integrable g AddCircle.haarAddCircle)
    (x : AddCircle (1 : ℝ)) (U : Set (AddCircle (1 : ℝ)))
    (hU : IsOpen U) (hx : x ∈ U) (hfg : f =ᵐ[(AddCircle.haarAddCircle (T := 1)).restrict U] g) :
    Tendsto (fun N : ℕ => partialSum N f x - partialSum N g x) atTop (𝓝 0) :=
  P102.Periodic.partialSum_localization 1 f g hf hg x U hU hx hfg

private theorem offset_one (v : ℝ) :
    P102.Periodic.Expected.Dini.offset 1 v = (((2 * Real.pi)⁻¹ * v : ℝ) : AddCircle (1 : ℝ)) := by
  simp [P102.Periodic.Expected.Dini.offset, div_eq_mul_inv, mul_comm]

private theorem bvSide_comp_mul (φ : ℝ → ℂ) (a : ℂ) {η c : ℝ} (hc : 0 < c)
    (hb : BoundedVariationOn φ (Ioo 0 η))
    (ha : Tendsto φ (𝓝[>] 0) (𝓝 a)) :
    P102.Periodic.Expected.DirichletJordan.BVSide (fun v => φ (c * v)) a (η / c) := by
  have hpreimage : (fun v : ℝ => c * v) ⁻¹' Ioo 0 η = Ioo 0 (η / c) := by
    rw [preimage_const_mul_Ioo₀ _ _ hc, zero_div]
  have hmaps : MapsTo (fun v : ℝ => c * v) (Ioo 0 (η / c)) (Ioo 0 η) := by
    rw [← hpreimage]
    exact fun _ hv => hv
  have hmono : Monotone (fun v : ℝ => c * v) := fun _ _ h => mul_le_mul_of_nonneg_left h hc.le
  have hscale : Tendsto (fun v : ℝ => c * v) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun v : ℝ => c * v) := continuous_const.mul continuous_id
      have hzero : Tendsto (fun v : ℝ => c * v) (𝓝 0) (𝓝 (c * 0)) :=
        hcont.continuousAt.tendsto
      simpa only [mul_zero] using hzero.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with v hv
      exact mul_pos hc hv
  exact ⟨φ ∘ (fun v => c * v),
    ne_top_of_le_ne_top hb (eVariationOn.comp_le_of_monotoneOn φ _ (hmono.monotoneOn _) hmaps),
    EventuallyEq.rfl, ha.comp hscale⟩

/-- Two local one-sided BV bounds imply convergence to the midpoint of the one-sided limits. -/
theorem partialSum_tendsto_of_boundedVariation (f : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) (x : AddCircle (1 : ℝ)) (aPlus aMinus : ℂ)
    (hPlus : Tendsto (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aPlus))
    (hMinus : Tendsto (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aMinus))
    (hBV : ∃ η : ℝ, 0 < η ∧
      BoundedVariationOn (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (Ioo 0 η) ∧
      BoundedVariationOn (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (Ioo 0 η)) :
    Tendsto (fun N : ℕ => partialSum N f x) atTop (𝓝 ((aPlus + aMinus) / 2)) := by
  obtain ⟨η, hη, hp, hm⟩ := hBV
  let c := (2 * Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  apply P102.Periodic.dirichlet_jordan 1 f hf x aPlus aMinus (η / c) (div_pos hη hc)
  · simpa only [offset_one, c] using bvSide_comp_mul _ _ hc hp hPlus
  · simpa only [offset_one, c] using bvSide_comp_mul _ _ hc hm hMinus

private theorem integrableOn_dini_side (φ : ℝ → ℂ) (a : ℂ) (q : ℝ → ℝ) (η : ℝ)
    (hφ : IntegrableOn φ (Ioo 0 η))
    (hq : ∀ t ∈ Ioo 0 η, 0 ≤ q t)
    (h : IntegrableOn (fun t => (‖φ t - a‖ + q t) / t) (Ioo 0 η)) :
    IntegrableOn (fun t => ‖φ t - a‖ / t) (Ioo 0 η) := by
  apply h.mono'
  · exact (hφ.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.div₀
      measurable_id.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (hq t ht)) ht.1.le

private theorem integrableOn_dini_comp_mul (φ : ℝ → ℂ) (a : ℂ) {η c : ℝ} (hc : 0 < c)
    (h : IntegrableOn (fun t => ‖φ t - a‖ / t) (Ioo 0 η)) :
    IntegrableOn (fun v => ‖φ (c * v) - a‖ / v) (Ioo 0 (η / c)) := by
  have hi := (h.integrable_indicator measurableSet_Ioo).comp_mul_left' hc.ne'
  have hpreimage : (fun v : ℝ => c * v) ⁻¹' Ioo 0 η = Ioo 0 (η / c) := by
    rw [preimage_const_mul_Ioo₀ _ _ hc, zero_div]
  have hscaled : IntegrableOn (fun v => ‖φ (c * v) - a‖ / (c * v)) (Ioo 0 (η / c)) := by
    apply (integrable_indicator_iff measurableSet_Ioo).mp
    simpa only [← indicator_comp_right, Function.comp_def, hpreimage] using hi
  refine (hscaled.const_mul c).congr (Eventually.of_forall fun v => ?_)
  change c * (‖φ (c * v) - a‖ / (c * v)) = ‖φ (c * v) - a‖ / v
  rw [mul_div_left_comm, div_mul_cancel_left₀ hc.ne', div_eq_mul_inv]

/-- Finiteness of the sum of one-sided Dini integrals gives the same midpoint limit. -/
theorem partialSum_tendsto_of_dini (f : AddCircle (1 : ℝ) → ℂ)
    (hf : Integrable f AddCircle.haarAddCircle) (x : AddCircle (1 : ℝ)) (aPlus aMinus : ℂ)
    (_hPlus : Tendsto (fun t : ℝ => f (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aPlus))
    (_hMinus : Tendsto (fun t : ℝ => f (x - (t : AddCircle (1 : ℝ)))) (𝓝[>] 0) (𝓝 aMinus))
    (hDini : ∃ η : ℝ, 0 < η ∧ IntegrableOn (fun t : ℝ =>
      (‖f (x + (t : AddCircle (1 : ℝ))) - aPlus‖ +
        ‖f (x - (t : AddCircle (1 : ℝ))) - aMinus‖) / t) (Ioo 0 η)) :
    Tendsto (fun N : ℕ => partialSum N f x) atTop (𝓝 ((aPlus + aMinus) / 2)) := by
  obtain ⟨η, hη, hd⟩ := hDini
  let b := min η 1
  have hb : 0 < b := lt_min hη zero_lt_one
  have hsub : Ioo 0 b ⊆ Icc (0 : ℝ) (0 + 1) := by
    intro t ht
    exact ⟨ht.1.le, ht.2.le.trans (by simpa only [zero_add] using min_le_right η 1)⟩
  have hpInt := (P102.Periodic.integrableOn_circle_interval 1 (fun y => f (x + y))
    (hf.comp_add_left x) 0).mono_set hsub
  have hmInt := (P102.Periodic.integrableOn_circle_interval 1 (fun y => f (x - y))
    (hf.comp_sub_left x) 0).mono_set hsub
  have hdb := hd.mono_set (Ioo_subset_Ioo le_rfl (min_le_left η 1))
  have hp := integrableOn_dini_side _ aPlus _ b hpInt (fun _ _ => norm_nonneg _) hdb
  have hm := integrableOn_dini_side _ aMinus _ b hmInt (fun _ _ => norm_nonneg _)
    (by simpa only [add_comm] using hdb :
      IntegrableOn (fun t : ℝ => (‖f (x - (t : AddCircle (1 : ℝ))) - aMinus‖ +
        ‖f (x + (t : AddCircle (1 : ℝ))) - aPlus‖) / t) (Ioo 0 b))
  let c := (2 * Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  apply P102.Periodic.dini_separate 1 f hf x aPlus aMinus (b / c) (b / c)
    (div_pos hb hc) (div_pos hb hc)
  · simpa only [offset_one, c] using integrableOn_dini_comp_mul _ _ hc hp
  · simpa only [offset_one, c] using integrableOn_dini_comp_mul _ _ hc hm

end AN06.Fourier
