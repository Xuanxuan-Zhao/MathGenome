import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.Erasure
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.SelectedTests
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.FinitePast
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ComplexConjugate ENNReal

namespace ShiftLimits

noncomputable section

open SelectedTestsSpec (Ω past)
open MomentsSpec (fourierMoment)

open private canonicalLaw_exists_rotation integral_rotatedCharacter continuous_circleCharacter
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.Erasure

private theorem pastWord_measurable (m : ℕ) : Measurable[selectedField past] (pastWord m) := by
  let j (k : Fin m) : past := ⟨-(m : ℤ) + k.val, by
    change -(m : ℤ) + (k.val : ℤ) < 0
    have := k.isLt
    omega⟩
  let _ : MeasurableSpace Ω := selectedField past
  exact Measurable.of_eval fun k =>
    (measurable_pi_apply (j k)).comp (Measurable.of_comap_le le_rfl :
      Measurable (selectedProjection past))

private theorem pastMean_norm {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle}
    (h : IsNoiseRepresentation X Y ν) (a : ℤ)
    (hf : Integrable (fun x : Ω => (x 0 : ℂ) ^ a) X.toMeasure) :
    ∀ᵐ x ∂X.toMeasure,
      ‖(X.toMeasure[fun x : Ω => (x 0 : ℂ) ^ a | selectedField past]) x‖ =
        ‖fourierMoment ν a‖ := by
  let I := observedSites true 0
  let O := observedPath I (id : Ω → Ω)
  have hO : Measurable O := measurable_observedPath measurable_id
  have hrot := ae_of_ae_map hO.aemeasurable (canonicalLaw_exists_rotation h)
  have he := siteConditionalExpectation_ae_eq_integral X.toMeasure I 0
    (X := id) measurable_id (continuous_circleCharacter a).stronglyMeasurable hf
  filter_upwards [he, hrot] with x hx hr
  obtain ⟨v, hv⟩ := hr
  change ‖siteConditionalExpectation X.toMeasure I id 0 (fun z : Circle => (z : ℂ) ^ a) x‖ = _
  rw [hx, hv, integral_rotatedCharacter]
  simp [norm_zpow]

/-- The optimal correlation in modulus with bounded continuous finite-past tests. -/
theorem finitePast_predictionSupremum : FinitePastSpec.predictionSupremumStatement := by
  intro X Y ν h a
  let μ : Measure Ω := X
  let f (x : Ω) : ℂ := (x 0 : ℂ) ^ a
  let q := μ[f | selectedField past]
  let c := ‖fourierMoment ν a‖
  let S : Set ℝ := {r | ∃ (m : ℕ) (P : C((Fin m → Circle), ℂ)),
    1 ≤ m ∧ (∀ z, ‖P z‖ ≤ 1) ∧ r = ‖∫ x, f x * conj (P (pastWord m x)) ∂μ‖}
  change sSup S = c
  have hfNorm (x : Ω) : ‖f x‖ = 1 := by simp [f, norm_zpow]
  have hf : Integrable f μ := Integrable.of_bound
    (((continuous_circleCharacter a).measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable)
    1 (ae_of_all _ fun x => (hfNorm x).le)
  have hqNorm : ∀ᵐ x ∂μ, ‖q x‖ = c := pastMean_norm h a hf
  have hfield := selectedField_le past
  have hq : StronglyMeasurable[selectedField past] q := stronglyMeasurable_condExp
  have hint (u : Ω → ℂ) (hu : Measurable[selectedField past] u)
      (hub : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) : Integrable (fun x => f x * conj (u x)) μ :=
    hf.mul_bdd (Complex.continuous_conj.measurable.comp (hu.mono hfield le_rfl)).aestronglyMeasurable
      (show ∀ᵐ x ∂μ, ‖conj (u x)‖ ≤ 1 by simpa using hub)
  have hpull (g : Ω → ℂ) (hg : Measurable[selectedField past] g)
      (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1) :
      (∫ x, f x * conj (g x) ∂μ) = ∫ x, q x * conj (g x) ∂μ := by
    have hconj : Measurable[selectedField past] (fun x => conj (g x)) :=
      Complex.continuous_conj.measurable.comp hg
    have he := condExp_bilin_of_aestronglyMeasurable_right
      (ContinuousLinearMap.mul ℝ ℂ) hconj.stronglyMeasurable.aestronglyMeasurable (hint g hg hb) hf
    change μ[fun x => f x * conj (g x) | selectedField past] =ᵐ[μ]
      (fun x => q x * conj (g x)) at he
    rw [← integral_condExp hfield, integral_congr_ae he]
  have hupper : ∀ r ∈ S, r ≤ c := by
    rintro r ⟨m, P, _, hP, rfl⟩
    rw [hpull (fun x => P (pastWord m x)) (P.continuous.measurable.comp (pastWord_measurable m))
      (ae_of_all _ fun x => hP (pastWord m x))]
    have hb : ∀ᵐ x ∂μ, ‖q x * conj (P (pastWord m x))‖ ≤ c := by
      filter_upwards [hqNorm] with x hx
      simpa [norm_mul, hx] using mul_le_mul_of_nonneg_left (hP (pastWord m x)) (norm_nonneg _ : 0 ≤ c)
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const hb
  have hzero : 0 ∈ S := ⟨1, 0, le_rfl, by simp, by simp⟩
  have hbdd : BddAbove S := ⟨c, hupper⟩
  refine le_antisymm (csSup_le ⟨0, hzero⟩ hupper) ?_
  by_cases hc : c = 0
  · rw [hc]
    exact le_csSup hbdd hzero
  have hcpos : 0 < c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc)
  let t (x : Ω) : ℂ := q x / (c : ℂ)
  have htm : Measurable[selectedField past] t := hq.measurable.div_const _
  have htNorm : ∀ᵐ x ∂μ, ‖t x‖ = 1 := by
    filter_upwards [hqNorm] with x hx
    simp [t, hx, abs_of_pos hcpos, hc]
  have htbound : ∀ᵐ x ∂μ, ‖t x‖ ≤ 1 := htNorm.mono fun _ hx => hx.le
  have ht := Integrable.of_bound (htm.mono hfield le_rfl).aestronglyMeasurable 1 htbound
  have hphase : (∫ x, f x * conj (t x) ∂μ) = (c : ℂ) := by
    rw [hpull t htm htbound]
    apply integral_eq_const
    filter_upwards [hqNorm] with x hx
    rw [show conj (t x) = conj (q x) / (c : ℂ) by simp [t],
      ← mul_div_assoc, Complex.mul_conj', hx, pow_two, mul_div_cancel_right₀ _]
    exact_mod_cast hc
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, P, hm, hP, hnear⟩ := exists_pastWord_continuous_approx X 1 t
    (ENNReal.ofReal ε) le_rfl ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε)
    htm.stronglyMeasurable.aestronglyMeasurable (memLp_one_iff_integrable.mpr ht)
  let g := P ∘ pastWord m
  have hg : Measurable[selectedField past] g :=
    P.continuous.measurable.comp (pastWord_measurable m)
  have hgNorm (x : Ω) : ‖g x‖ ≤ 1 :=
    (P.norm_coe_le_norm (pastWord m x)).trans (hP htbound)
  let d := g - t
  have hd : Integrable d μ := (Integrable.of_bound (hg.mono hfield le_rfl).aestronglyMeasurable
    1 (ae_of_all _ hgNorm)).sub ht
  have hnear' : (∫ x, ‖d x‖ ∂μ) < ε := by
    rw [integral_norm_eq_lintegral_enorm hd.aestronglyMeasurable]
    change eLpNorm d 1 μ < ENNReal.ofReal ε at hnear
    rw [eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable] at hnear
    exact ((ENNReal.toReal_lt_toReal hnear.ne_top ENNReal.ofReal_ne_top).2 hnear).trans_eq
      (ENNReal.toReal_ofReal hε.le)
  let z := ∫ x, f x * conj (g x) ∂μ
  have hz : ‖z‖ ≤ sSup S := le_csSup hbdd ⟨m, P, hm, fun w =>
    (P.norm_coe_le_norm w).trans (hP htbound), rfl⟩
  have hdiff : z - (c : ℂ) = ∫ x, f x * conj (d x) ∂μ := by
    rw [← hphase, show z = ∫ x, f x * conj (g x) ∂μ by rfl,
      ← integral_sub (hint g hg (ae_of_all _ hgNorm)) (hint t htm htbound)]
    simp [d, mul_sub]
  have herr : ‖z - (c : ℂ)‖ ≤ ∫ x, ‖d x‖ ∂μ := by
    rw [hdiff]
    exact (norm_integral_le_integral_norm _).trans_eq (by simp [hfNorm])
  have htriangle := norm_add_le ((c : ℂ) - z) z
  rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos, norm_sub_rev] at htriangle
  linarith

end

end ShiftLimits
