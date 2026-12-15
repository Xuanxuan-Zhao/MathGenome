import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadon
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Geo05

variable {X Z : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Z]

private theorem exists_normalized_density_near (m : Measure X) [IsProbabilityMeasure m]
    {i : X → Z} (hi : Isometry i) {ρ : X → ℝ} (hρ : Integrable ρ m)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ₁ : (∫ x, ρ x ∂m) = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : C(Z, ℝ), (∀ z, 0 < f z) ∧ (∫ x, f (i x) ∂m) = 1 ∧
      (∫ x, ‖f (i x) - ρ x‖ ∂m) ≤ 4 * ε := by
  obtain ⟨u, hu, hu_int⟩ := hρ.exists_boundedContinuous_integral_sub_le hε
  let v : C(X, ℝ) := ⟨fun x ↦ max ε (u x), continuous_const.max u.continuous⟩
  obtain ⟨g, hgε, hgi⟩ := v.exists_extension_forall_mem_of_isClosedEmbedding
    (t := Set.Ici ε) (fun x ↦ le_max_left ε (u x)) ⟨ε, Set.mem_Ici.mpr le_rfl⟩ hi.isClosedEmbedding
  have hg_int : Integrable (fun x ↦ g (i x)) m :=
    (g.continuous.comp hi.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_error : (∫ x, ‖g (i x) - ρ x‖ ∂m) ≤ 2 * ε := by
    calc
      (∫ x, ‖g (i x) - ρ x‖ ∂m) ≤ ∫ x, ‖ρ x - u x‖ + ε ∂m := by
        apply integral_mono (hg_int.sub hρ).norm ((hρ.sub hu_int).norm.add (integrable_const ε))
        intro x
        have hgi' : g (i x) = max ε (u x) := congrFun hgi x
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [hgi', Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
        have h₁ := le_abs_self (ρ x - u x)
        have h₂ := neg_le_abs (ρ x - u x)
        constructor
        · linarith [le_max_right ε (u x)]
        · rw [← max_sub_sub_right, max_le_iff]
          refine ⟨?_, ?_⟩
          · linarith [hρ₀ x, abs_nonneg (ρ x - u x)]
          · linarith
      _ ≤ 2 * ε := by
        have hadd := integral_add (hρ.sub hu_int).norm (integrable_const ε)
        simp only [Pi.sub_apply] at hadd
        rw [hadd]
        simp only [integral_const, probReal_univ, one_smul]
        linarith
  let a := ∫ x, g (i x) ∂m
  have ha : 0 < a := hε.trans_le (calc
    ε = ∫ _ : X, ε ∂m := by simp
    _ ≤ a := integral_mono (integrable_const ε) hg_int fun x ↦ hgε (i x))
  let f : C(Z, ℝ) := ⟨fun z ↦ g z / a, g.continuous.div_const a⟩
  have hf_pos (z : Z) : 0 < f z := div_pos (hε.trans_le (hgε z)) ha
  have hf₁ : (∫ x, f (i x) ∂m) = 1 := by
    change (∫ x, g (i x) / a ∂m) = 1
    rw [integral_div, div_self ha.ne']
  have hf_int : Integrable (fun x ↦ f (i x)) m :=
    (f.continuous.comp hi.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨f, hf_pos, hf₁, ?_⟩
  have hmass : ‖1 - a‖ ≤ ∫ x, ‖g (i x) - ρ x‖ ∂m := by
    rw [norm_sub_rev, ← hρ₁, ← integral_sub hg_int hρ]
    exact norm_integral_le_integral_norm _
  -- The normalized function has mass one, so the rescaling error is the mass defect.
  have hscale : (∫ x, ‖f (i x) - g (i x)‖ ∂m) = ‖1 - a‖ := by
    calc
      _ = ∫ x, ‖1 - a‖ * f (i x) ∂m := by
        apply integral_congr_ae
        filter_upwards with x
        have hfg : g (i x) = a * f (i x) := by
          change g (i x) = a * (g (i x) / a)
          rw [← mul_div_assoc, mul_comm a, mul_div_cancel_right₀ _ ha.ne']
        have heq : f (i x) - g (i x) = (1 - a) * f (i x) := by rw [hfg]; ring
        rw [heq, norm_mul, Real.norm_of_nonneg (hf_pos _).le]
      _ = _ := by rw [integral_const_mul, hf₁, mul_one]
  calc
    (∫ x, ‖f (i x) - ρ x‖ ∂m) ≤ ∫ x, ‖f (i x) - g (i x)‖ + ‖g (i x) - ρ x‖ ∂m := by
      apply integral_mono (hf_int.sub hρ).norm
        ((hf_int.sub hg_int).norm.add (hg_int.sub hρ).norm)
      intro x
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * ε := by
      have hadd := integral_add (hf_int.sub hg_int).norm (hg_int.sub hρ).norm
      simp only [Pi.sub_apply] at hadd
      rw [hadd, hscale]
      linarith

/-- Strictly positive continuous densities on the common compact space approximate the
endpoint density in (L^1) and give narrowly convergent probabilities. -/
theorem exists_positive_continuous_density_approximation [CompactSpace Z]
    (i : X → Z) (hi : Isometry i)
    (μ m : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hμm : μ ≪ m) :
    ∃ (f : ℕ → C(Z, ℝ)) (ν : ℕ → ProbabilityMeasure X),
      (∀ n z, 0 < f n z) ∧
      (∀ n, (∫ x, f n (i x) ∂m) = 1) ∧
      (∀ n, (ν n : Measure X) = m.withDensity (fun x ↦ ENNReal.ofReal (f n (i x)))) ∧
      Tendsto (fun n ↦ ∫ x, ‖f n (i x) - entropyDensity μ m x‖ ∂m) atTop (𝓝 0) ∧
      Tendsto ν atTop (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure X)) := by
  let ρ := entropyDensity μ m
  have hρ := integrable_entropyDensity μ m
  have hρ₁ : (∫ x, ρ x ∂m) = 1 := by
    simpa [ρ, entropyDensity, Specs.Geo05.entropyDensity] using Measure.integral_toReal_rnDeriv hμm
  choose f hf hf₁ herror using fun n : ℕ ↦
    exists_normalized_density_near m hi hρ (entropyDensity_nonneg μ m) hρ₁
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hf_cont (n : ℕ) : Continuous (fun x ↦ f n (i x)) :=
    (f n).continuous.comp hi.continuous
  have hf_int (n : ℕ) : Integrable (fun x ↦ f n (i x)) m :=
    (hf_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let ν (n : ℕ) : ProbabilityMeasure X :=
    ⟨m.withDensity (fun x ↦ ENNReal.ofReal (f n (i x))), by
      rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hf_int n) (Eventually.of_forall fun x ↦ (hf n _).le),
        hf₁ n, ENNReal.ofReal_one]⟩
  have hL1 : Tendsto (fun n ↦ ∫ x, ‖f n (i x) - ρ x‖ ∂m) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) herror ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
  refine ⟨f, ν, hf, hf₁, fun _ ↦ rfl, hL1, ?_⟩
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto (μs := ν)
    (μ := (⟨μ, inferInstance⟩ : ProbabilityMeasure X))).2
  intro φ
  have hνφ (n : ℕ) :
      (∫ x, φ x ∂(ν n : Measure X)) = ∫ x, f n (i x) * φ x ∂m := by
    change (∫ x, φ x ∂m.withDensity (fun x ↦ ENNReal.ofReal (f n (i x)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (hf_cont n).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal, (hf n _).le]
  have hμφ : (∫ x, φ x ∂μ) = ∫ x, ρ x * φ x ∂m :=
    (integral_toReal_rnDeriv_mul hμm).symm
  have hbounded_int {r : X → ℝ} (hr : Integrable r m) :
      Integrable (fun x ↦ r x * φ x) m :=
    hr.mul_bdd φ.continuous.aestronglyMeasurable
      (Eventually.of_forall φ.norm_coe_le_norm)
  simp_rw [hνφ]
  change Tendsto (fun n ↦ ∫ x, f n (i x) * φ x ∂m) atTop (𝓝 (∫ x, φ x ∂μ))
  rw [hμφ, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hL1.mul_const ‖φ‖)
  rw [← integral_sub (hbounded_int (hf_int n)) (hbounded_int hρ)]
  calc
    _ ≤ ∫ x, ‖f n (i x) * φ x - ρ x * φ x‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f n (i x) - ρ x‖ * ‖φ‖ ∂m := by
      apply integral_mono ((hbounded_int (hf_int n)).sub (hbounded_int hρ)).norm
        (((hf_int n).sub hρ).norm.mul_const ‖φ‖)
      intro x
      simp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm x) (norm_nonneg _)
    _ = _ := integral_mul_const _ _

end Geo05
