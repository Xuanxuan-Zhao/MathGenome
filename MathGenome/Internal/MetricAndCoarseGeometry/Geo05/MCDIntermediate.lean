import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCDIntegrals
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MDimensionLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory unitInterval
open scoped ENNReal Topology

namespace Geo05

private theorem tendsto_inverse_dimension :
    Tendsto (fun n : ℝ ↦ 1 / n) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun n : ℝ ↦ n⁻¹) atTop (𝓝 0))

private theorem tendsto_reciprocalDensity {X : Type*} [MeasurableSpace X]
    (μ m : Measure X) (x : X) (hx : 0 < entropyDensity μ m x) :
    Tendsto (fun n : ℝ ↦ reciprocalDensity n μ m x) atTop (𝓝 1) := by
  have hnegative : Tendsto (fun n : ℝ ↦ -(1 / n)) atTop (𝓝 0) := by
    simpa only [neg_zero] using tendsto_inverse_dimension.neg
  have hpow := (Real.continuousAt_const_rpow hx.ne' :
    ContinuousAt (fun p : ℝ ↦ entropyDensity μ m x ^ p) 0).tendsto.comp
      hnegative
  simpa [reciprocalDensity, hx, Function.comp_def] using ENNReal.tendsto_ofReal hpow

private theorem tendsto_powerEntropy {X : Type*} [MeasurableSpace X]
    (μ m : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure m] :
    Tendsto (fun n : ℝ ↦ powerEntropy (1 - 1 / n) μ m) atTop
      (𝓝 (∫ x, entropyDensity μ m x ∂m)) := by
  have hp : ∀ᶠ n : ℝ in atTop, 0 < 1 - 1 / n ∧ 1 - 1 / n < 1 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    have hn₀ : 0 < n := zero_lt_one.trans hn
    exact ⟨sub_pos.mpr ((div_lt_iff₀ hn₀).mpr (by simpa using hn)),
      sub_lt_self _ (one_div_pos.mpr hn₀)⟩
  change Tendsto (fun n : ℝ ↦ ∫ x, entropyDensity μ m x ^ (1 - 1 / n) ∂m) atTop _
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ 1 + entropyDensity μ m x) ?_ ?_
    ((integrable_const 1).add (integrable_entropyDensity μ m)) ?_
  · filter_upwards [hp] with n hn
    exact (integrable_entropyDensity_rpow μ m _ hn.1 hn.2).aestronglyMeasurable
  · filter_upwards [hp] with n hn
    apply Eventually.of_forall
    intro x
    have hx := entropyDensity_nonneg μ m x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
    by_cases h : entropyDensity μ m x ≤ 1
    · exact (Real.rpow_le_one hx h hn.1.le).trans (le_add_of_nonneg_right hx)
    · exact (Real.rpow_le_self_of_one_le (le_of_not_ge h) hn.2.le).trans
        (le_add_of_nonneg_left zero_le_one)
  · apply Eventually.of_forall
    intro x
    by_cases hx : entropyDensity μ m x = 0
    · rw [hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hp] with n hn
      exact (Real.zero_rpow hn.1.ne').symm
    · have hpow := (Real.continuousAt_const_rpow hx :
        ContinuousAt (fun p : ℝ ↦ entropyDensity μ m x ^ p) 1).tendsto.comp
          (by simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub tendsto_inverse_dimension)
      simpa [Function.comp_def] using hpow

/-- Every interior marginal of a single CD witness with absolutely continuous
endpoints is absolutely continuous with respect to the reference probability. -/
theorem IsCDPlan.absolutelyContinuous {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (K N : ℝ) (m μ₀ μ₁ : ProbabilityMeasure X)
    (plan : DynamicalPlan X) (hμ₀ : μ₀.toMeasure ≪ m.toMeasure)
    (hμ₁ : μ₁.toMeasure ≪ m.toMeasure) (hplan : IsCDPlan K N m μ₀ μ₁ plan)
    (t : I) (ht₀ : 0 < (t : ℝ)) (ht₁ : (t : ℝ) < 1) :
    (timeMarginal t plan).toMeasure ≪ m.toMeasure := by
  let q := endpointLaw plan
  let μ := (timeMarginal t plan).toMeasure
  let F (n : ℝ) (z : X × X) :=
    MDistortion.tau K n (1 - (t : ℝ)) (dist z.1 z.2) *
      reciprocalDensity n μ₀.toMeasure m.toMeasure z.1 +
    MDistortion.tau K n (t : ℝ) (dist z.1 z.2) *
      reciprocalDensity n μ₁.toMeasure m.toMeasure z.2
  have hq : q ∈ couplings μ₀ μ₁ := hplan.1.1
  -- The accepted version-independence theorem `cdIntegralVersions` permits using
  -- the canonical reciprocal densities throughout.
  have hF : ∀ᵐ z ∂q.toMeasure, Tendsto (fun n ↦ F n z) atTop (𝓝 1) := by
    filter_upwards [endpointDensitiesPosFinite m μ₀ μ₁ q hq hμ₀ hμ₁] with z hz
    have hρ₀ : 0 < entropyDensity μ₀.toMeasure m.toMeasure z.1 :=
      ENNReal.toReal_pos hz.1.1.ne' hz.1.2.ne
    have hρ₁ : 0 < entropyDensity μ₁.toMeasure m.toMeasure z.2 :=
      ENNReal.toReal_pos hz.2.1.ne' hz.2.2.ne
    have hτ₀ := MDimensionLimit.tendsto_tau K (1 - (t : ℝ)) (dist z.1 z.2)
      (sub_pos.mpr ht₁) (sub_lt_self _ ht₀) dist_nonneg
    have hτ₁ := MDimensionLimit.tendsto_tau K (t : ℝ) (dist z.1 z.2) ht₀ ht₁ dist_nonneg
    have h₀ := ENNReal.Tendsto.mul hτ₀ (Or.inr ENNReal.one_ne_top)
      (tendsto_reciprocalDensity _ _ _ hρ₀) (Or.inl one_ne_zero)
    have h₁ := ENNReal.Tendsto.mul hτ₁ (Or.inr ENNReal.one_ne_top)
      (tendsto_reciprocalDensity _ _ _ hρ₁) (Or.inl one_ne_zero)
    have hsum : ENNReal.ofReal (1 - (t : ℝ)) + ENNReal.ofReal (t : ℝ) = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht₁.le) ht₀.le, sub_add_cancel, ENNReal.ofReal_one]
    simpa only [F, mul_one, hsum] using h₀.add h₁
  have hFatou : 1 ≤ liminf (fun n ↦ cdIntegral K n t m μ₀ μ₁ q) atTop := by
    calc
      1 = ∫⁻ z, liminf (fun n ↦ F n z) atTop ∂q.toMeasure := by
        rw [lintegral_congr_ae (hF.mono fun z hz ↦ hz.liminf_eq)]
        simp
      _ ≤ _ := lintegral_liminf_le (fun n ↦ cdIntegrandMeasurable K n t m μ₀ μ₁)
  have hmass : 1 ≤ ENNReal.ofReal (∫ x, entropyDensity μ m.toMeasure x ∂m.toMeasure) := by
    calc
      1 ≤ liminf (fun n ↦ cdIntegral K n t m μ₀ μ₁ q) atTop := hFatou
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (powerEntropy (1 - 1 / n) μ m.toMeasure)) atTop :=
        liminf_le_liminf ((eventually_ge_atTop N).mono fun n hn ↦ hplan.2 n hn t ht₀ ht₁)
      _ = _ := (ENNReal.tendsto_ofReal (tendsto_powerEntropy μ m.toMeasure)).liminf_eq
  have hle := Measure.withDensity_rnDeriv_le μ m.toMeasure
  have huniv : (m.toMeasure.withDensity (μ.rnDeriv m.toMeasure)) Set.univ = μ Set.univ := by
    apply le_antisymm (hle Set.univ)
    have hr := Measure.setIntegral_toReal_rnDeriv_eq_withDensity (μ := μ) (ν := m.toMeasure)
      Set.univ
    rw [setIntegral_univ] at hr
    change (∫ x, entropyDensity μ m.toMeasure x ∂m.toMeasure) =
      ((m.toMeasure.withDensity (μ.rnDeriv m.toMeasure)) Set.univ).toReal at hr
    rw [hr, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hmass
    simpa [μ] using hmass
  change μ ≪ m.toMeasure
  rw [← Measure.eq_of_le_of_measure_univ_eq hle huniv]
  exact withDensity_absolutelyContinuous _ _

end Geo05
