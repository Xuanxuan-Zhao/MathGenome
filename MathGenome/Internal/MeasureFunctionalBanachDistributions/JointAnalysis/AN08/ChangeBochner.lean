import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory
universe u v

namespace JointAnalysis.AN08.ChangeBochner

theorem null_inter_pos :
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ ν : Measure Ω) (h : Ω → ℝ),
    Measurable h → ν = μ.withDensity (fun x => ENNReal.ofReal (h x)) →
    ∀ N : Set Ω, ν N = 0 → μ (N ∩ {x | 0 < h x}) = 0 := by
  intro Ω m μ ν h hm hν N hN
  rw [hν, withDensity_apply_eq_zero hm.ennreal_ofReal] at hN
  rw [Set.inter_comm]
  apply measure_mono_null _ hN
  intro x hx
  exact ⟨(ENNReal.ofReal_pos.mpr hx.1).ne', hx.2⟩

theorem changeBochner :
  ∀ {Ω : Type u} {E : Type v} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Ω → ℝ),
    (∀ x, 0 ≤ h x) → Measurable h → Integrable h μ →
    ν = μ.withDensity (fun x => ENNReal.ofReal (h x)) →
    ∀ f : Ω → E, Integrable f ν →
      Integrable (fun x => h x • f x) μ ∧
      (∀ x, h x = 0 → h x • f x = 0) ∧
      (∫ x, ‖h x • f x‖ ∂μ) = (∫ x, ‖f x‖ ∂ν) ∧
      ∀ A : Set Ω, MeasurableSet A →
        (∫ x in A, h x • f x ∂μ) = ∫ x in A, f x ∂ν := by
  intro Ω E m inst ns comp μ ν finμ finν h hpos hm _hi hν f hf
  rw [hν] at hf ⊢
  have hw := hm.ennreal_ofReal
  have hfin (ρ : Measure Ω) : ∀ᵐ x ∂ρ, ENNReal.ofReal (h x) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hreal (x : Ω) : (ENNReal.ofReal (h x)).toReal = h x :=
    ENNReal.toReal_ofReal (hpos x)
  refine ⟨?_, fun x hx => by rw [hx, zero_smul], ?_, ?_⟩
  · simpa only [hreal] using
      (integrable_withDensity_iff_integrable_smul' hw (hfin μ)).mp hf
  · rw [integral_withDensity_eq_integral_toReal_smul hw (hfin μ)]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos _), hreal, smul_eq_mul]
  · intro A hA
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hw (hfin _) f hA]
    simp only [hreal]

end JointAnalysis.AN08.ChangeBochner
