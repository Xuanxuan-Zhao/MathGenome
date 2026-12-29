import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGibbsEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTConfinement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
namespace A056.OT
open private transfer from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy

variable {d : ℕ} {K : ℝ} {V : E d → ℝ}

private theorem potentialBounds (hK : 0 < K) (hV : Continuous V)
    (hc : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2))
    (μ : ProbabilityMeasure (E d)) :
    Admissible (μ : Measure (E d)) (fun x => ↑(V x)) ∧
    ⊥ < potentialIntegral V μ ∧
    (potentialIntegral V μ < ⊤ → Integrable V (μ : Measure (E d))) := by
  obtain ⟨C, hC⟩ := quadraticLowerBound hK hV hc
  have hb (x : E d) : -C ≤ V x := by
    have h : 0 ≤ K / 4 * ‖x‖ ^ 2 := by positivity
    linarith [hC x]
  obtain ⟨ha, eq⟩ := integral_shift (μ := (μ : Measure (E d))) (b := -C)
    hV.measurable.coe_real_ereal (fun x => EReal.coe_le_coe_iff.mpr (hb x))
  unfold potentialIntegral
  rw [eq]
  refine ⟨ha, EReal.bot_lt_add_iff.mpr ⟨(EReal.coe_ennreal_ne_bot _).bot_lt,
    EReal.bot_lt_coe _⟩, fun h => ?_⟩
  have hi : Integrable (fun x => V x - -C) (μ : Measure (E d)) := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hV.measurable.sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => sub_nonneg.mpr (hb x))).mp
    intro he
    simp only [Pi.sub_apply] at he
    simp only [← EReal.coe_sub, EReal.real_coe_toENNReal, he, EReal.coe_ennreal_top,
      EReal.top_add_coe, lt_self_iff_false] at h
  simpa using hi.add (integrable_const (-C))

private theorem gibbsDensity (hV : Continuous V) (h₀ : 0 < gibbsMass V)
    (hfin : gibbsMass V < ∞) :
    ∃ g : E d → ℝ, Measurable g ∧ (∀ x, 0 < g x) ∧
    (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (g x)) =
      (gibbsLaw V h₀ hfin : Measure (E d)) ∧
    ∀ x, log (g x) = -V x - log (gibbsMass V).toReal := by
  have hz := ENNReal.toReal_pos h₀.ne' hfin.ne
  refine ⟨fun x => exp (-V x) / (gibbsMass V).toReal, by fun_prop,
    fun x => div_pos (exp_pos _) hz, ?_, ?_⟩
  · change _ = (gibbsMass V)⁻¹ • (euclideanVolume d).withDensity
      (fun x => ENNReal.ofReal (exp (-V x)))
    rw [← withDensity_smul _ (by fun_prop)]
    congr 1
    funext x
    dsimp only
    rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, ← ENNReal.toReal_inv,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h₀.ne')]
  · intro x
    rw [log_div (exp_pos _).ne' hz.ne', log_exp]

private theorem entropyRatio (μ m : ProbabilityMeasure (E d)) {g r : E d → ℝ}
    (hg : Measurable g) (hp : ∀ x, 0 < g x)
    (hm : (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (g x)) =
      (m : Measure (E d)))
    (hr : Measurable r) (hn : ∀ x, 0 ≤ r x)
    (he : (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (r x)) =
      (μ : Measure (E d))) :
    relativeEntropy μ m = integral (euclideanVolume d)
      (fun x => ↑(r x * log (r x / g x))) := by
  let u := fun x => r x / g x
  have hu : Measurable u := hr.div hg
  have huμ : (m : Measure (E d)).withDensity (fun x => ENNReal.ofReal (u x)) =
      (μ : Measure (E d)) := by
    rw [← hm, ← withDensity_mul _ hg.ennreal_ofReal hu.ennreal_ofReal]
    refine Eq.trans ?_ he
    congr 1
    funext x
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hp x).le, u, mul_div_cancel₀ _ (hp x).ne']
  rw [relativeEntropy_density μ m hu.aemeasurable
    (Eventually.of_forall fun x => div_nonneg (hn x) (hp x).le) huμ]
  unfold integral
  rw [density_lintegral hg.ennreal_ofReal.aemeasurable hm,
      density_lintegral hg.ennreal_ofReal.aemeasurable hm]
  simp only [← EReal.coe_neg, EReal.real_coe_toENNReal, ← ENNReal.ofReal_mul (hp _).le,
    mul_neg, ← mul_assoc, u, mul_div_cancel₀ _ (hp _).ne']

theorem gibbsEntropy : Spec.gibbsEntropy := by
  intro d _ K hK V hV hc h₀ hfin μ hμ
  obtain ⟨g, hg, hp, hm, hlog⟩ := gibbsDensity hV h₀ hfin
  obtain ⟨hv, hvb, _⟩ := potentialBounds hK hV hc μ
  by_cases hac : (μ : Measure (E d)) ≪ euclideanVolume d
  · let r := entropyDensity μ (euclideanVolume d)
    obtain ⟨hr, hn, he⟩ := OTEntropy.densityLaw μ _ hac
    let c := log (gibbsMass V).toReal
    have ha : Admissible (μ : Measure (E d)) (fun _ => (c : EReal)) :=
      ⟨measurable_const, fun _ => EReal.coe_ne_bot _,
        (integrable_const (μ := (μ : Measure (E d))) (-c)).lintegral_lt_top⟩
    obtain ⟨hs, es⟩ := integral_add hv ha
    rw [integral_real (integrable_const c), integral_const, probReal_univ, one_smul] at es
    simp only [← EReal.coe_add] at hs es
    obtain ⟨hw, ew⟩ := transfer (f := fun x => V x + c) hr hn he (hV.measurable.add measurable_const) hs
    have eq := (integral_add (entropy_admissible μ hμ hac) hw).2
    rw [ew, es, ← add_assoc] at eq
    rw [entropyRatio μ _ hg hp hm hr hn he]
    unfold entropy entropyAgainst potentialIntegral
    rw [ite_eq_left hac, ← eq]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change (↑(r x * log (r x / g x)) : EReal) =
      ↑(r x * log (r x)) + ↑(r x * (V x + c))
    by_cases hx : r x = 0
    · simp [hx]
    rw [← EReal.coe_add, log_div hx (hp x).ne', hlog]
    unfold c
    congr 1
    ring
  · have hnot : ¬ (μ : Measure (E d)) ≪ (gibbsLaw V h₀ hfin : Measure (E d)) := by
      rw [← hm]
      exact fun h => hac (h.trans (withDensity_absolutelyContinuous _ _))
    unfold entropy relativeEntropy entropyAgainst
    rw [ite_eq_right hnot, ite_eq_right hac, EReal.top_add_of_ne_bot hvb.ne',
      EReal.top_add_coe]

theorem gibbsEntropy_finite : Spec.gibbsEntropy_finite := by
  intro d hd K hK V hV hc h₀ hfin μ hμ h
  rw [gibbsEntropy hd hK hV hc h₀ hfin μ hμ] at h
  obtain ⟨_, hv, hi⟩ := potentialBounds hK hV hc μ
  have he : ⊥ < entropy μ :=
    lt_of_lt_of_le (EReal.bot_lt_coe _) (entropy_lowerBound μ hμ zero_lt_one)
  have ht : potentialIntegral V μ < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    rw [e, EReal.add_top_of_ne_bot he.ne', EReal.top_add_coe] at h
    exact lt_irrefl _ h
  refine ⟨⟨he, lt_top_iff_ne_top.mpr ?_⟩, ⟨hv, ht⟩, hi ht⟩
  intro e
  rw [e, EReal.top_add_of_ne_bot hv.ne', EReal.top_add_coe] at h
  exact lt_irrefl _ h

theorem gibbsEntropy_self : Spec.gibbsEntropy_self := by
  intro d hd K hK V hV hc h₀ hfin
  obtain ⟨_, _, _, hμ, _⟩ := confinement hd hK hV hc
  apply gibbsEntropy_finite hd hK hV hc h₀ hfin _ hμ
  rw [relativeEntropy_self]
  exact EReal.coe_lt_top 0

end A056.OT
