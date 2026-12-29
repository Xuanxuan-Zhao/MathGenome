import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOStrict
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C01_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace A056.OT.JKO

variable {X : Type} [MeasurableSpace X] {a b : ℝ} {n : ℕ}

private def mix (a b : ℝ) (μ ν : Measure X) :=
  ENNReal.ofReal a • μ + ENNReal.ofReal b • ν

private lemma mixProb (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (μ ν : ProbabilityMeasure X) : IsProbabilityMeasure (mix a b (μ : Measure X) (ν : Measure X)) := by
  constructor
  simp [mix, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add ha.le hb.le, hab]

private lemma mixInt {μ ν : Measure X} {f : X → ℝ}
    (h : Integrable f μ) (k : Integrable f ν) : Integrable f (mix a b μ ν) :=
  (h.smul_measure ENNReal.ofReal_ne_top).add_measure (k.smul_measure ENNReal.ofReal_ne_top)

private lemma mixEq (ha : 0 < a) (hb : 0 < b) {μ ν : Measure X} {f : X → ℝ}
    (h : Integrable f μ) (k : Integrable f ν) :
    (∫ x, f x ∂mix a b μ ν) = a * (∫ x, f x ∂μ) + b * (∫ x, f x ∂ν) := by
  rw [mix, integral_add_measure (h.smul_measure ENNReal.ofReal_ne_top)
    (k.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le, smul_eq_mul, smul_eq_mul]

variable {μ ν σ : Law n}

private lemma costBound (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hσ : (σ.law : Measure (E n)) = mix a b μ.law ν.law) (p : Law n) :
    Wp p σ ^ 2 ≤ a * Wp p μ ^ 2 + b * Wp p ν ^ 2 := by
  obtain ⟨π,hπ⟩ := exists_powerOptimal p μ
  obtain ⟨ρ,hρ⟩ := exists_powerOptimal p ν
  let γ : ProbabilityMeasure (E n × E n) := ⟨_, mixProb ha hb hab π ρ⟩
  have hg : γ ∈ couplings p.law σ.law := by
    obtain ⟨px,py⟩ := mem_couplings_iff.mp hπ.1
    obtain ⟨rx,ry⟩ := mem_couplings_iff.mp hρ.1
    apply mem_couplings_iff.mpr
    change (mix a b (π : Measure (E n × E n)) (ρ : Measure (E n × E n))).map Prod.fst = _ ∧ (mix a b (π : Measure (E n × E n)) (ρ : Measure (E n × E n))).map Prod.snd = _
    unfold mix
    constructor
    · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
        Measure.map_smul _ measurable_fst.aemeasurable, px, rx, ← add_smul,
        ← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one, one_smul]
    · rw [Measure.map_add _ _ measurable_snd, Measure.map_smul _ measurable_snd.aemeasurable,
        Measure.map_smul _ measurable_snd.aemeasurable, py, ry, hσ]
      rfl
  have eqn (q : Law n) {η} (h : IsPowerOptimal p q η) :
      Wp p q ^ 2 = ∫ z, dist z.1 z.2 ^ (2 : ℝ) ∂(η : Measure (E n × E n)) := by
    apply EReal.coe_injective
    rw [← Real.rpow_two, wp_rpow, ← h.2, planCost_power (μ := p) (ν := q) h.1]
  rw [eqn μ hπ, eqn ν hρ, ← mixEq ha hb (couplingMoment one_le_two p.2 μ.2 hπ.1)
    (couplingMoment one_le_two p.2 ν.2 hρ.1)]
  apply EReal.coe_le_coe_iff.mp
  rw [← Real.rpow_two, wp_rpow]
  have h := iInf₂_le (f := fun π (_ : π ∈ couplings p.law σ.law) =>
    planCost (powerCost 2) π) γ hg
  rw [planCost_power (μ := p) (ν := σ) hg] at h
  exact h

private lemma finiteInt {m : Measure X} {f : X → ℝ} (hf : Measurable f)
    (hn : (∫⁻ x, ENNReal.ofReal (-f x) ∂m) < ∞)
    (ht : integral m (fun x => ↑(f x)) ≠ ⊤) : Integrable f m := by
  have hp : (∫⁻ x, ENNReal.ofReal (f x) ∂m) < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    apply ht
    change ((∫⁻ x, ENNReal.ofReal (f x) ∂m) : EReal) -
      ((∫⁻ x, ENNReal.ofReal (-f x) ∂m) : EReal) = ⊤
    rw [e, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hn.ne, EReal.top_sub_coe]
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) + ENNReal.ofReal (-f x) ∂m := by
      apply lintegral_mono
      intro x
      simp only [Real.norm_eq_abs]
      rcases le_total 0 (f x) with h | h
      · rw [abs_of_nonneg h]; exact le_self_add
      · rw [abs_of_nonpos h]; exact le_add_self
    _ < ∞ := by
      rw [lintegral_add_left hf.ennreal_ofReal]
      exact ENNReal.add_lt_top.mpr ⟨hp,hn⟩

private abbrev dens (μ : Law n) := entropyDensity μ.law (euclideanVolume n)
private def ent (μ : Law n) (x : E n) := dens μ x * Real.log (dens μ x)

private lemma entMeas (μ : Law n) : Measurable (ent μ) := by
  have h : Measurable (dens μ) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  exact h.mul h.log

private lemma parts {V : E n → ℝ} (hv : ∀ x, 0 ≤ V x) (hm : Measurable V)
    (hl : freeEnergy V μ.law ≠ ⊥) (hu : freeEnergy V μ.law ≠ ⊤) :
    (μ.law : Measure (E n)) ≪ euclideanVolume n ∧
    Integrable (ent μ) (euclideanVolume n) ∧ Integrable V (μ.law : Measure (E n)) := by
  obtain ⟨he,hp⟩ := EReal.add_ne_bot_iff.mp hl
  have het : entropy μ.law ≠ ⊤ := fun e => hu (by rw [freeEnergy,e,EReal.top_add_of_ne_bot hp])
  have hpt : potentialIntegral V μ.law ≠ ⊤ := fun e => hu (by rw [freeEnergy,e,EReal.add_top_of_ne_bot he])
  have ac : (μ.law : Measure (E n)) ≪ euclideanVolume n := by
    by_contra h
    exact het (by simp [entropy,entropyAgainst,h])
  rw [entropy,entropyAgainst,if_pos ac] at het
  refine ⟨ac, finiteInt (entMeas μ) (entropy_admissible μ.law μ.2 ac).2.2 het,
    finiteInt hm ?_ hpt⟩
  simp [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (hv _))]

private lemma densMix (ha : 0 < a) (hb : 0 < b)
    (hσ : (σ.law : Measure (E n)) = mix a b μ.law ν.law) :
    ∀ᵐ x ∂euclideanVolume n, dens σ x = a * dens μ x + b * dens ν x := by
  unfold dens entropyDensity
  rw [hσ, mix]
  let m := euclideanVolume n
  let u := (μ.law : Measure (E n))
  let v := (ν.law : Measure (E n))
  have : IsFiniteMeasure (ENNReal.ofReal a • u) := u.smul_finite ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal b • v) := v.smul_finite ENNReal.ofReal_ne_top
  filter_upwards [Measure.rnDeriv_add (ENNReal.ofReal a • u) (ENNReal.ofReal b • v) m,
    Measure.rnDeriv_smul_left_of_ne_top u m (ENNReal.ofReal_ne_top (r := a)),
    Measure.rnDeriv_smul_left_of_ne_top v m (ENNReal.ofReal_ne_top (r := b)),
    u.rnDeriv_lt_top m, v.rnDeriv_lt_top m] with x hx hu hv fu fv
  simp only [u,v,m] at hx hu hv fu fv
  rw [hx, Pi.add_apply, hu, hv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fu.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fv.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb.le]

private lemma strictEnt (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hσ : (σ.law : Measure (E n)) = mix a b μ.law ν.law) (hne : μ ≠ ν)
    (u : (μ.law : Measure (E n)) ≪ euclideanVolume n)
    (v : (ν.law : Measure (E n)) ≪ euclideanVolume n)
    (w : (σ.law : Measure (E n)) ≪ euclideanVolume n)
    (hi : Integrable (ent μ) (euclideanVolume n))
    (hj : Integrable (ent ν) (euclideanVolume n)) :
    Integrable (ent σ) (euclideanVolume n) ∧
    (∫ x, ent σ x ∂euclideanVolume n) <
      a * (∫ x, ent μ x ∂euclideanVolume n) + b * (∫ x, ent ν x ∂euclideanVolume n) := by
  let g := fun x => a * ent μ x + b * ent ν x
  have hg : Integrable g (euclideanVolume n) := (hi.const_mul a).add (hj.const_mul b)
  have hd := densMix ha hb hσ
  have le : ent σ ≤ᵐ[euclideanVolume n] g := by
    filter_upwards [hd] with x hx
    unfold ent
    rw [hx]
    exact Real.strictConvexOn_mul_log.convexOn.2
      (show dens μ x ∈ Set.Ici (0 : ℝ) from ENNReal.toReal_nonneg)
      (show dens ν x ∈ Set.Ici (0 : ℝ) from ENNReal.toReal_nonneg) ha.le hb.le hab
  have hs : Integrable (ent σ) (euclideanVolume n) := by
    apply finiteInt (entMeas σ) (entropy_admissible σ.law σ.2 w).2.2
    have h : integral (euclideanVolume n) (fun x => ↑(ent σ x)) ≤
        integral (euclideanVolume n) (fun x => ↑(g x)) :=
      integral_mono_ae (le.mono fun _ hx => EReal.coe_le_coe_iff.mpr hx)
    rw [integral_real hg] at h
    exact (h.trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨hs, ?_⟩
  have eqg : (∫ x, g x ∂euclideanVolume n) =
      a * (∫ x, ent μ x ∂euclideanVolume n) + b * (∫ x, ent ν x ∂euclideanVolume n) := by
    unfold g
    rw [MeasureTheory.integral_add (hi.const_mul a) (hj.const_mul b),
      integral_const_mul, integral_const_mul]
  rw [← eqg]
  refine lt_of_le_of_ne (MeasureTheory.integral_mono_ae hs hg le) ?_
  intro he
  have heq := (integral_eq_iff_of_ae_le hs hg le).mp he
  apply hne
  apply Subtype.ext
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.law : Measure (E n)) = (ν.law : Measure (E n))
  refine (OTEntropy.densityLaw _ _ u).2.2.symm.trans
    (Eq.trans (withDensity_congr_ae ?_) (OTEntropy.densityLaw _ _ v).2.2)
  filter_upwards [hd, heq] with x hx he'
  apply congrArg ENNReal.ofReal
  by_contra h
  have lt := Real.strictConvexOn_mul_log.2
    (show dens μ x ∈ Set.Ici (0 : ℝ) from ENNReal.toReal_nonneg)
    (show dens ν x ∈ Set.Ici (0 : ℝ) from ENNReal.toReal_nonneg) h ha hb hab
  apply lt.ne
  unfold ent at he'
  rw [hx] at he'
  exact he'

private lemma energyEq {V : E n → ℝ} (h : (μ.law : Measure (E n)) ≪ euclideanVolume n)
    (hi : Integrable (ent μ) (euclideanVolume n)) (hv : Integrable V (μ.law : Measure (E n))) :
    freeEnergy V μ.law = ↑((∫ x, ent μ x ∂euclideanVolume n) +
      (∫ x, V x ∂(μ.law : Measure (E n)))) := by
  rw [freeEnergy, entropy, entropyAgainst, if_pos h, potentialIntegral, EReal.coe_add,
    ← integral_real hi, ← integral_real hv]
  rfl

theorem objective_strict : Spec.objective_strict := by
  intro n V τ hv hc ht p μ ν hne hl hu kl ku a b ha hb hab
  let q : ProbabilityMeasure (E n) := ⟨_, mixProb ha hb hab μ.law ν.law⟩
  have hq : HasFiniteMoment 2 q :=
    ⟨0, mixInt ((momentAtIff one_le_two μ.law 0).mp μ.2)
      ((momentAtIff one_le_two ν.law 0).mp ν.2)⟩
  let σ : Law n := ⟨q,hq⟩
  have hσ : (σ.law : Measure (E n)) = mix a b μ.law ν.law := rfl
  obtain ⟨u,i,j⟩ := parts (μ := μ) hv hc.continuous.measurable hl hu
  obtain ⟨v,k,l⟩ := parts (μ := ν) hv hc.continuous.measurable kl ku
  have w : (σ.law : Measure (E n)) ≪ euclideanVolume n :=
    (u.smul_left (ENNReal.ofReal a)).add_left (v.smul_left (ENNReal.ofReal b))
  obtain ⟨s,t⟩ := strictEnt ha hb hab hσ hne u v w i k
  have r : Integrable V (σ.law : Measure (E n)) := mixInt j l
  have e := energyEq (μ := σ) w s r
  refine ⟨σ, hσ, by rw [e]; simp, by rw [e]; simp, ?_⟩
  have c : penalty τ p σ ≤ a * penalty τ p μ + b * penalty τ p ν := by
    unfold penalty
    rw [← mul_div_assoc, ← mul_div_assoc b, ← add_div]
    exact div_le_div_of_nonneg_right (costBound ha hb hab hσ p) (by positivity)
  unfold objective
  rw [e, energyEq (μ := μ) u i j, energyEq (μ := ν) v k l]
  simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  rw [hσ, mixEq ha hb j l]
  linarith only [c,t]

end A056.OT.JKO
