import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.NonnegativeChange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Defs

open MeasureTheory
open scoped ENNReal
universe u v
namespace JointAnalysis.AN03.C03_07
open JointAnalysis.AN03.NonnegativeChange

variable {X : Type u} [MeasurableSpace X]
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  (μ ρ : Measure X) (w : X → ℝ≥0∞) (hw : Measurable w)
  (h : ∀ E : Set X, MeasurableSet E → ρ E = ∫⁻ x in E, w x ∂μ)

include hw h

theorem nonnegative_change (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂ρ) = ∫⁻ x, f x * w x ∂μ :=
  lintegral_change μ ρ w hw h f hf

theorem scalar_change (f : X → K) (hf : Measurable f) (hi : Integrable f ρ) :
    μ {x | w x = ∞ ∧ 0 < ‖f x‖ₑ} = 0 ∧
    Measurable (fun x => (w x).toReal • f x) ∧
    (∀ x, w x = ∞ → (w x).toReal • f x = 0) ∧
    (∀ᵐ x ∂μ, ‖(w x).toReal • f x‖ₑ = ‖f x‖ₑ * w x) ∧
    Integrable (fun x => (w x).toReal • f x) μ ∧
    (∫ x, f x ∂ρ) = ∫ x, (w x).toReal • f x ∂μ := by
  have fin : (∫⁻ x, ‖f x‖ₑ * w x ∂μ) < ∞ := by
    rw [← nonnegative_change μ ρ w hw h _ hf.enorm]
    exact hi.hasFiniteIntegral
  have hz : ∀ᵐ x ∂μ, w x = ∞ → f x = 0 := by
    filter_upwards [ae_lt_top (hf.enorm.mul hw) fin.ne] with x hx ht
    by_contra hn
    exact hx.ne (by rw [Pi.mul_apply, ht, ENNReal.mul_top (mt enorm_eq_zero.mp hn)])
  have hm : Measurable (fun x => (w x).toReal • f x) := hw.ennreal_toReal.smul hf
  have hn : ∀ᵐ x ∂μ, ‖(w x).toReal • f x‖ₑ = ‖f x‖ₑ * w x := by
    filter_upwards [hz] with x hx
    by_cases ht : w x = ∞
    · simp [hx ht]
    rw [enorm_smul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ht, mul_comm]
  refine ⟨?_, hm, fun x ht => by simp [ht], hn,
    ⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · apply measure_mono_null _ (ae_iff.mp hz)
    intro x hx he
    exact hx.2.ne' (enorm_eq_zero.mpr (he hx.1))
  · unfold HasFiniteIntegral
    exact (lintegral_congr_ae hn).trans_lt fin
  · let S := {x | w x < ∞}
    have hs : MeasurableSet S := measurableSet_lt hw measurable_const
    have ht : ∀ᵐ x ∂μ.restrict S, w x < ∞ := ae_restrict_mem hs
    have hzρ : ∀ᵐ x ∂ρ, x ∉ S → f x = 0 := by
      rw [eq_withDensity μ ρ w hw h, ae_withDensity_iff hw]
      filter_upwards [hz] with x hx _ hxS
      exact hx (not_lt_top_iff.mp hxS)
    calc
      _ = ∫ x in S, f x ∂ρ := (setIntegral_eq_integral_of_ae_compl_eq_zero hzρ).symm
      _ = ∫ x in S, (w x).toReal • f x ∂μ := by
        rw [eq_withDensity μ ρ w hw h, restrict_withDensity hs,
          integral_withDensity_eq_integral_toReal_smul hw ht]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have he : w x = ∞ := not_lt_top_iff.mp hx
        simp [he]

theorem density_change (ν : VectorMeasure X K) (f : X → K)
    (hf : Measurable f) (hi : Integrable f ρ)
    (hν : ∀ E : Set X, MeasurableSet E → ν E = ∫ x in E, f x ∂ρ) :
    Measurable (fun x => (w x).toReal • f x) ∧
    Integrable (fun x => (w x).toReal • f x) μ ∧
    ∀ E : Set X, MeasurableSet E → ν E = ∫ x in E, (w x).toReal • f x ∂μ := by
  obtain ⟨_, hm, _, _, hi', _⟩ := scalar_change μ ρ w hw h f hf hi
  refine ⟨hm, hi', ?_⟩
  intro E hE
  obtain ⟨_, _, _, _, _, he⟩ := scalar_change μ ρ w hw h (E.indicator f)
    (hf.indicator hE) (hi.indicator hE)
  rw [hν E hE, ← integral_indicator hE, he, ← integral_indicator hE]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ E <;> simp [hx]

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
theorem density_congr (f g : X → K) (he : f =ᵐ[ρ] g) :
    (fun x => (w x).toReal • f x) =ᵐ[μ] (fun x => (w x).toReal • g x) := by
  rw [eq_withDensity μ ρ w hw h] at he
  filter_upwards [(ae_withDensity_iff hw).mp he] with x hx
  by_cases hz : w x = 0
  · simp [hz]
  · rw [hx hz]

end JointAnalysis.AN03.C03_07
