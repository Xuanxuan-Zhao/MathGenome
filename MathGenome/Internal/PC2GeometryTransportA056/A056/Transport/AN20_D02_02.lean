import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerTails
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntegralRules
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D02_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C05_05

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace A056.OT

abbrev Energy.internalEnergy {d : ℕ} := @A056.OT.internalEnergy d

private lemma measurableU {U : ℝ → ℝ} (hU : ContinuousOn U (Ici 0)) :
    Measurable (fun z : ℝ≥0∞ => U z.toReal) := by
  have h : Continuous (fun x : ℝ => U (max x 0)) :=
    hU.comp_continuous (continuous_id.max continuous_const) (fun x => mem_Ici.mpr (le_max_right x 0))
  simpa only [Function.comp_def, max_eq_left ENNReal.toReal_nonneg] using
    h.measurable.comp ENNReal.measurable_toReal

private lemma negFinite {X : Type} [MeasurableSpace X] {m : Measure X} {f : X → ℝ}
    (h : Integrable (fun x => max (-f x) 0) m) :
    (∫⁻ x, ENNReal.ofReal (-f x) ∂m) < ∞ :=
  lt_of_le_of_lt (lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (le_max_left _ _))
    h.lintegral_lt_top

theorem energyDensity : Spec.energyDensity := by
  intro d hd U hU C q hq h1 hb μ w hw he
  have hm := (measurableU hU).comp_aemeasurable hw
  have hi := integrableNegativePart hd hq h1 μ.2 hw he
    (f := fun x => U (w x).toReal) (C := C)
    (hm.neg.max aemeasurable_const).aestronglyMeasurable
    (Eventually.of_forall fun x => hb _ ENNReal.toReal_nonneg)
  have hac : (μ.law : Measure (E d)) ≪ volume := he ▸ withDensity_absolutelyContinuous _ _
  have eq : internalEnergy U μ = integral volume (fun x => (U (w x).toReal : EReal)) := by
    simp only [internalEnergy, ite_eq_left hac]
    apply integral_congr_ae
    filter_upwards [density_unique (Measure.measurable_rnDeriv _ _).aemeasurable hw
      ((Measure.withDensity_rnDeriv_eq _ _ hac).trans he.symm)] with x hx
    simp only [hx]
  refine ⟨hi, ?_, eq⟩
  rw [eq, integral, sub_eq_add_neg]
  have hn := negFinite (f := fun x => U (w x).toReal) hi
  apply EReal.add_ne_bot_iff.mpr
  exact ⟨by simp, by simp only [← EReal.coe_neg, EReal.real_coe_toENNReal]; rw [← EReal.coe_ennreal_toReal hn.ne]; simp⟩

private lemma ratioMass {d : ℕ} {m : Measure (E d)} [IsFiniteMeasure m]
    {w : E d → ℝ≥0∞} (hw : Measurable w) (he : volume.withDensity w = m)
    {U : ℝ → ℝ} (hz : U 0 = 0) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (a * (U (w x).toReal / (w x).toReal)) ∂m) =
    ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (U (w x).toReal) := by
  rw [density_lintegral hw.aemeasurable he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [(density_bounds hw.aemeasurable he).1] with x hx
  by_cases h : w x = 0
  · simp [h,hz]
  have hp := ENNReal.toReal_pos h hx.ne
  rw [← ENNReal.ofReal_toReal hx.ne] -- replace the outside factor
  simp only [ENNReal.toReal_ofReal hp.le]
  rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_mul ha,
    mul_left_comm, mul_div_cancel₀ _ hp.ne']

private def weighted {d : ℕ} (U : ℝ → ℝ) (w : E d → ℝ≥0∞) (a : ℝ)
    (x : E d) : EReal := ↑(a * (U (w x).toReal / (w x).toReal))

private lemma transportEnergy {d : ℕ} {μ : Pp (E d) 2 (by norm_num)}
    {m : Measure (E d)} {S : E d → E d} (hS : Measurable S) (hs : m.map S = μ.law)
    {w : E d → ℝ≥0∞} (hw : Measurable w) (he : volume.withDensity w = μ.law)
    {U : ℝ → ℝ} (hU : ContinuousOn U (Ici 0)) (hz : U 0 = 0) {a : ℝ} (ha : 0 ≤ a)
    (hi : Integrable (fun x => max (-U (w x).toReal) 0))
    (eq : internalEnergy U μ = integral volume (fun x => (U (w x).toReal : EReal))) :
    Admissible m (weighted U w a ∘ S) ∧
    integral m (weighted U w a ∘ S) = (a : EReal) * internalEnergy U μ := by
  have hm : Measurable (weighted U w a) :=
    (measurable_const.mul (((measurableU hU).comp hw).div hw.ennreal_toReal)).coe_real_ereal
  have hn : (∫⁻ x, (-(weighted U w a x)).toENNReal ∂(μ.law : Measure (E d))) =
      ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (-U (w x).toReal) := by
    simpa only [weighted, neg_div, mul_neg, ← EReal.coe_neg, EReal.real_coe_toENNReal] using
      ratioMass hw he (U := fun r => -U r) (by simp [hz]) ha
  constructor
  · refine ⟨hm.comp hS, fun x => EReal.coe_ne_bot _, ?_⟩
    change (∫⁻ x, (-(weighted U w a (S x))).toENNReal ∂m) < ∞
    rw [← lintegral_map (f := fun x => (-weighted U w a x).toENNReal) hm.neg.ereal_toENNReal hS, hs, hn]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (negFinite (f := fun x => U (w x).toReal) hi)
  · rw [← integral_map hS.aemeasurable hm.aemeasurable, hs, eq, integral, integral, hn]
    have hp := ratioMass hw he hz ha
    change ((∫⁻ x, ENNReal.ofReal (a * (U (w x).toReal / (w x).toReal))
      ∂(μ.law : Measure (E d))) : EReal) - _ = _
    rw [hp, EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ha) (EReal.coe_ne_top _)]
    simp only [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left ha]
    rfl

private lemma psiRatio {d : ℕ} (hd : 1 ≤ d) (U : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    let s := x ^ (-(1 / (d : ℝ)))
    s ^ d * U ((s ^ d)⁻¹) = U x / x := by
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  dsimp only
  rw [← Real.rpow_mul_natCast hx.le, neg_mul, div_mul_cancel₀ _ hn,
    Real.rpow_neg hx.le, Real.rpow_one, inv_inv, div_eq_mul_inv, mul_comm]

theorem mccann : Spec.mccann := by
  intro d hd U hU _ hz Ψ hc hm C q hq h1 hb μ ν γ hμ hν hg
  refine ⟨hg, congrArg _ hg.1, congrArg _ hg.2.1, ?_⟩
  intro t ht ht'
  simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero]
  obtain ⟨π, hπ, hγ⟩ := displacementOfGeodesic (by norm_num) μ ν γ hg
  obtain ⟨w, hw, ew, _⟩ := density_exists hμ
  obtain ⟨v, hv, ev, _⟩ := density_exists hν
  obtain ⟨_, r, S, T, hr, er, hS, hT, _, _, es, et, _, hpt⟩ :=
    inverseInterpolation hd μ ν hw.aemeasurable ew hv.aemeasurable ev hπ t ht ht'
  let m : Measure (E d) := (γ t).law
  have em : m = (interpolationLaw π t : Measure (E d)) := by
    unfold m
    rw [hγ]
  have er' : volume.withDensity r = (γ t).law := er.trans em.symm
  have es' : m.map S = μ.law := by rw [em]; exact es
  have et' : m.map T = ν.law := by rw [em]; exact et
  have ha := sub_pos.mpr ht'
  obtain ⟨iw, _, eqw⟩ := energyDensity hd hU hq h1 hb μ hw.aemeasurable ew
  obtain ⟨iv, _, eqv⟩ := energyDensity hd hU hq h1 hb ν hv.aemeasurable ev
  obtain ⟨ir, _, eqr⟩ := energyDensity hd hU hq h1 hb (γ t) hr.aemeasurable er'
  obtain ⟨aw, iw'⟩ := transportEnergy hS.continuous.measurable es' hw ew hU hz ha.le iw eqw
  obtain ⟨av, iv'⟩ := transportEnergy hT.continuous.measurable et' hv ev hU hz ht.le iv eqv
  obtain ⟨_, ir'⟩ := transportEnergy (m := m) measurable_id (Measure.map_id) hr er'
    hU hz (show (0 : ℝ) ≤ 1 by norm_num) ir eqr
  rw [EReal.coe_one, one_mul] at ir'
  rw [← ir', ← iw', ← iv', ← (integral_add aw av).2]
  apply integral_mono_ae
  rw [em]
  filter_upwards [hpt] with z h
  obtain ⟨pr, fr, pw, fw, pv, fv, _, _, hle⟩ := h
  have xr := ENNReal.toReal_pos pr.ne' fr.ne
  have xw := ENNReal.toReal_pos pw.ne' fw.ne
  have xv := ENNReal.toReal_pos pv.ne' fv.ne
  have px := Real.rpow_pos_of_pos xw (-(1 / (d : ℝ)))
  have py := Real.rpow_pos_of_pos xv (-(1 / (d : ℝ)))
  have pz := Real.rpow_pos_of_pos xr (-(1 / (d : ℝ)))
  have hcv := hc.2 (mem_Ioi.mpr px) (mem_Ioi.mpr py) ha.le ht.le (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hcv
  have hi := (hm (mem_Ioi.mpr (add_pos (mul_pos ha px) (mul_pos ht py)))
    (mem_Ioi.mpr pz) hle).trans hcv
  change (↑((1 : ℝ) * (U (r z).toReal / (r z).toReal)) : EReal) ≤
    ↑((1 - (t : ℝ)) * (U (w (S z)).toReal / (w (S z)).toReal)) +
    ↑((t : ℝ) * (U (v (T z)).toReal / (v (T z)).toReal))
  rw [one_mul, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← psiRatio hd U xr, ← psiRatio hd U xw, ← psiRatio hd U xv]
  exact hi

end A056.OT
