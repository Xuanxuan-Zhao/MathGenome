import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Filter Real InformationTheory
open scoped ENNReal
noncomputable section
namespace A056.OT

theorem gaussianMass_bounds : Spec.gaussianMass_bounds := by
  intro d α hα
  apply ENNReal.toReal_pos_iff.mp
  unfold gaussianMass
  rw [← integral_eq_lintegral_of_nonneg_ae
    (f := fun x : E d => exp (-α * ‖x‖ ^ 2))
    (Eventually.of_forall fun _ => (exp_pos _).le) (by fun_prop)]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hα]
  positivity

private theorem normalized (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ m : ProbabilityMeasure (E d), (m : Measure (E d)) =
      (euclideanVolume d).withDensity
        (fun x => ENNReal.ofReal (exp (-α * ‖x‖ ^ 2) / (gaussianMass d α).toReal)) := by
  refine ⟨⟨(euclideanVolume d).withDensity (fun x => ENNReal.ofReal (exp (-α * ‖x‖ ^ 2) / (gaussianMass d α).toReal)), ⟨?_⟩⟩, rfl⟩
  have hb := gaussianMass_bounds d hα
  have hp := ENNReal.toReal_pos_iff.mpr hb
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_toReal hb.2.ne, div_eq_mul_inv]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact ENNReal.mul_inv_cancel hb.1.ne' hb.2.ne

private theorem transfer {X : Type*} [MeasurableSpace X] {σ ν : Measure X}
    [IsFiniteMeasure ν] {g f : X → ℝ} (hg : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (he : σ.withDensity (fun x => ENNReal.ofReal (g x)) = ν)
    (hf : Measurable f) (ha : Admissible ν (fun x => ↑(f x))) :
    Admissible σ (fun x => ↑(g x * f x)) ∧
    integral σ (fun x => ↑(g x * f x)) = integral ν (fun x => ↑(f x)) := by
  have aux (h : X → ℝ) :
      (∫⁻ x, ENNReal.ofReal (g x * h x) ∂σ) = ∫⁻ x, ENNReal.ofReal (h x) ∂ν := by
    rw [density_lintegral hg.ennreal_ofReal.aemeasurable he]
    simp only [ENNReal.ofReal_mul (hp _)]
  have neg : (∫⁻ x, (-(↑(g x * f x) : EReal)).toENNReal ∂σ) =
      ∫⁻ x, (-(↑(f x) : EReal)).toENNReal ∂ν := by
    simpa only [mul_neg, ← EReal.coe_neg, EReal.real_coe_toENNReal] using aux (fun x => -f x)
  refine ⟨⟨(hg.mul hf).coe_real_ereal, fun _ => EReal.coe_ne_bot _, neg ▸ ?_⟩, ?_⟩
  · exact ha.2.2
  · unfold integral
    rw [neg]
    simp only [EReal.real_coe_toENNReal, aux f]

variable {d : ℕ}

private theorem decomposition (μ m : ProbabilityMeasure (E d)) {g : E d → ℝ}
    (hg : Measurable g) (hp : ∀ x, 0 < g x)
    (he : (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (g x)) = (m : Measure (E d)))
    (hi : Integrable (fun x => log (g x)) (μ : Measure (E d)))
    (hac : (μ : Measure (E d)) ≪ euclideanVolume d) :
    Admissible (euclideanVolume d) (fun x =>
      ↑(entropyDensity μ (euclideanVolume d) x * log (entropyDensity μ (euclideanVolume d) x))) ∧
    entropy μ = relativeEntropy μ m + ((∫ x, log (g x) ∂(μ : Measure (E d))) : ℝ) := by
  let r := entropyDensity μ (euclideanVolume d)
  obtain ⟨hr, hn, hrμ⟩ := OTEntropy.densityLaw μ _ hac
  let u := fun x => r x / g x
  have hu : Measurable u := hr.div hg
  have hnu : ∀ x, 0 ≤ u x := fun x => div_nonneg (hn x) (hp x).le
  have gu (x) : g x * u x = r x := mul_div_cancel₀ _ (hp x).ne'
  have huμ : (m : Measure (E d)).withDensity (fun x => ENNReal.ofReal (u x)) =
      (μ : Measure (E d)) := by
    rw [← he, ← withDensity_mul _ hg.ennreal_ofReal hu.ennreal_ofReal, ← hrμ]
    congr 1
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hp x).le, gu]
  have ha : Admissible (m : Measure (E d)) (fun x => ↑(u x * log (u x))) := by
    apply (integral_shift (b := -1) (hu.mul hu.log).coe_real_ereal ?_).1
    intro x
    apply EReal.coe_le_coe_iff.mpr
    have := klFun_nonneg (hnu x)
    rw [klFun_apply] at this
    change -1 ≤ u x * log (u x)
    linarith [hnu x]
  have hb : Admissible (μ : Measure (E d)) (fun x => ↑(log (g x))) :=
    ⟨hg.log.coe_real_ereal, fun _ => EReal.coe_ne_bot _, hi.neg.lintegral_lt_top⟩
  obtain ⟨a, ea⟩ := transfer (f := fun x => u x * log (u x)) hg (fun x => (hp x).le) he (hu.mul hu.log) ha
  obtain ⟨b, eb⟩ := transfer hr hn hrμ hg.log hb
  have h := integral_add a b
  rw [ea, eb, integral_real hi, ← relativeEntropy_density μ m hu.aemeasurable
    (Eventually.of_forall hnu) huμ] at h
  have eq : (fun x => (↑(g x * (u x * log (u x))) : EReal) + ↑(r x * log (g x))) =
      fun x => (↑(r x * log (r x)) : EReal) := by
    funext x
    rw [← EReal.coe_add, ← mul_assoc, gu, ← mul_add]
    by_cases hx : r x = 0
    · simp [hx]
    · unfold u
      rw [log_div hx (hp x).ne', sub_add_cancel]
  change Admissible _ (fun x => ↑(g x * (u x * log (u x))) + ↑(r x * log (g x))) ∧
    integral _ (fun x => ↑(g x * (u x * log (u x))) + ↑(r x * log (g x))) = _ at h
  rw [eq] at h
  unfold entropy entropyAgainst
  rw [ite_eq_left hac]
  exact h

private theorem logGaussian (μ : ProbabilityMeasure (E d)) (hμ : HasFiniteMoment 2 μ)
    {α : ℝ} (hα : 0 < α) :
    let g := fun x : E d => exp (-α * ‖x‖ ^ 2) / (gaussianMass d α).toReal
    (∀ x, 0 < g x) ∧ Integrable (fun x => log (g x)) (μ : Measure (E d)) ∧
    (∫ x, log (g x) ∂(μ : Measure (E d))) =
      -α * (secondMoment μ).toReal - log (gaussianMass d α).toReal := by
  have hp := ENNReal.toReal_pos_iff.mpr (gaussianMass_bounds d hα)
  have hi : Integrable (fun x => ‖x‖ ^ 2) (μ : Measure (E d)) := by
    simpa only [Real.rpow_two] using (euclideanMomentIff (p := 2) (by norm_num) μ).mp hμ
  refine ⟨fun x => div_pos (exp_pos _) hp, ?_⟩
  simp only [log_div (exp_pos _).ne' hp.ne', log_exp]
  refine ⟨(hi.const_mul (-α)).sub (integrable_const _), ?_⟩
  rw [integral_sub (hi.const_mul (-α)) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg ‖x‖) hi.aestronglyMeasurable]
  rfl

theorem gaussianEntropy : Spec.gaussianEntropy := by
  intro d α hα
  obtain ⟨m, hm⟩ := normalized d hα
  refine ⟨m, hm, ?_⟩
  intro μ hμ
  by_cases hac : (μ : Measure (E d)) ≪ euclideanVolume d
  · obtain ⟨hp, hi, eq⟩ := logGaussian μ hμ hα
    rw [← eq]
    exact (decomposition μ m (by fun_prop) hp hm.symm hi hac).2
  · have hnot : ¬ (μ : Measure (E d)) ≪ (m : Measure (E d)) := by
      rw [hm]
      exact fun h => hac (h.trans (withDensity_absolutelyContinuous _ _))
    unfold entropy relativeEntropy entropyAgainst
    rw [ite_eq_right hac, ite_eq_right hnot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

theorem entropy_admissible : Spec.entropy_admissible := by
  intro d μ hμ hac
  obtain ⟨m, hm⟩ := normalized d zero_lt_one
  obtain ⟨hp, hi, _⟩ := logGaussian μ hμ zero_lt_one
  exact (decomposition μ m (by fun_prop) hp hm.symm hi hac).1

theorem entropy_lowerBound : Spec.entropy_lowerBound := by
  intro d μ hμ α hα
  obtain ⟨m, _, eq⟩ := gaussianEntropy d hα
  rw [eq μ hμ]
  exact le_add_of_nonneg_left (relativeEntropy_nonneg μ m)

end A056.OT
