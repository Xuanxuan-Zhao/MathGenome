import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStepVariation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPerturbation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTJKOData
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open MeasureTheory Filter Asymptotics
open scoped ContDiff Topology
namespace A056.OT.JKO
open Perturbation

private lemma sandwich {F P Q : ℝ → ℝ} {a c : ℝ}
    (hf : HasDerivAt F a 0) (hq : HasDerivAt Q c 0)
    (hm : ∀ᶠ h in 𝓝 (0 : ℝ), F 0 + P 0 ≤ F h + P h)
    (hu : ∀ h, P h ≤ Q h) (he : P 0 = Q 0) :
    a + c = 0 ∧ HasDerivAt P c 0 := by
  have hmin : IsLocalMin (fun h => F h + Q h) 0 := by
    filter_upwards [hm] with h hh
    change F 0 + Q 0 ≤ F h + Q h
    rw [← he]
    exact hh.trans (add_le_add_right (hu h) _)
  have hz := hmin.hasDerivAt_eq_zero (hf.add hq)
  refine ⟨hz, ?_⟩
  have hd : HasDerivAt (fun h => F h + P h) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h := hf.add hq
    rw [hz, hasDerivAt_iff_isLittleO_nhds_zero] at h
    refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨1, ?_⟩) h
    filter_upwards [hm] with x hx
    simp only [zero_add, smul_zero, sub_zero, one_mul, Real.norm_eq_abs, Pi.add_apply, ← he]
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    exact (sub_le_sub (add_le_add_right (hu x) _) le_rfl).trans (le_abs_self _)
  have hp := hd.sub hf
  simpa only [show (fun h => F h + P h) - F = P by ext; simp, show 0 - a = c by linarith] using hp

variable {n : ℕ} {V : E n → ℝ} {v : E n → E n}

private lemma shiftCont (hv : ContDiff ℝ ∞ v) (h : ℝ) : Continuous (shift v h) :=
  continuous_id.add (hv.continuous.const_smul h)

private lemma potentialDeriv (hV : ContDiff ℝ 1 V) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (m : Measure (E n)) [IsFiniteMeasure m]
    (hi : Integrable V m) :
    HasDerivAt (fun h => ∫ x, V (shift v h x) ∂m) (∫ x, fderiv ℝ V x (v x) ∂m) 0 := by
  let D := fun h x => fderiv ℝ V (shift v h x) (v x)
  have hd : Continuous (fun z : ℝ × E n => D z.1 z.2) :=
    ((hV.continuous_fderiv one_ne_zero).comp
      (continuous_snd.add (continuous_fst.smul (hv.continuous.comp continuous_snd)))).clm_apply
        (hv.continuous.comp continuous_snd)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (show IsCompact (tsupport v) from hc)).exists_bound_of_continuousOn hd.continuousOn
  have bd : ∀ᵐ x ∂m, ∀ h ∈ Set.Icc (-1 : ℝ) 1, ‖D h x‖ ≤ max C 0 := by
    refine Eventually.of_forall fun x h hh => ?_
    by_cases hx : x ∈ tsupport v
    · exact (hC (h,x) ⟨hh,hx⟩).trans (le_max_left _ _)
    · have hz : v x = 0 := by by_contra hn; exact hx (subset_tsupport v hn)
      simp [D, hz]
  have diff : ∀ᵐ x ∂m, ∀ h ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivAt (fun t => V (shift v t x)) (D h x) h := by
    refine Eventually.of_forall fun x h _ => ?_
    have hs : HasDerivAt (fun t => shift v t x) (v x) h := by
      simpa [shift] using (((hasDerivAt_id' h).smul_const (v x)).const_add x)
    exact ((hV.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt h hs
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun h x => V (shift v h x)) (F' := D) (bound := fun _ => max C 0)
    (μ := m) (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun h => (hV.continuous.comp (shiftCont hv h)).aestronglyMeasurable)
    (by simpa [shift] using hi)
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    bd (integrable_const _) diff
  simpa [D, shift] using H.2

variable {prev μ : Law n} {π : ProbabilityMeasure (E n × E n)} {τ : ℝ}

private def comparison (τ : ℝ) (v : E n → E n) (π : ProbabilityMeasure (E n × E n))
    (h : ℝ) := (∫ z, ‖shift v h z.1 - z.2‖ ^ 2 ∂(π : Measure (E n × E n))) / (2 * τ)

private lemma comparisonDeriv (ho : IsPowerOptimal μ prev π) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (ht : 0 < τ) :
    HasDerivAt (comparison τ v π)
      (τ⁻¹ * ∫ z, inner ℝ (z.1 - z.2) (v z.1) ∂(π : Measure (E n × E n))) 0 := by
  let m := (π : Measure (E n × E n))
  let A := fun z : E n × E n => ‖z.1 - z.2‖ ^ 2
  let B := fun z : E n × E n => inner ℝ (z.1 - z.2) (v z.1)
  let C := fun z : E n × E n => ‖v z.1‖ ^ 2
  have ha : Integrable A m := by
    simpa [A, m, Real.rpow_two, dist_eq_norm] using couplingMoment one_le_two μ.2 prev.2 ho.1
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuous hv.continuous
  have hC : Integrable C m := by
    refine (integrable_const (K^2)).mono' ((hv.continuous.comp continuous_fst).norm.pow 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    simp only [C, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖v z.1‖))]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _) _
  have hb : Integrable B m := by
    refine (ha.add hC).mono' ((continuous_fst.sub continuous_snd).inner
      (hv.continuous.comp continuous_fst)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => (norm_inner_le_norm _ _).trans ?_
    simp only [Pi.add_apply, A, C]
    nlinarith [sq_nonneg (‖z.1 - z.2‖ - ‖v z.1‖)]
  have eq : comparison τ v π = fun h =>
      ((∫ z, A z ∂m) + 2 * h * (∫ z, B z ∂m) + h^2 * (∫ z, C z ∂m)) / (2 * τ) := by
    funext h
    have e : (fun z : E n × E n => ‖shift v h z.1 - z.2‖ ^ 2) =
        fun z => A z + 2 * h * B z + h^2 * C z := by
      funext z
      rw [shift, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
      unfold A B C
      ring
    unfold comparison
    rw [e, MeasureTheory.integral_add (show Integrable (fun z => A z + 2 * h * B z) m from ha.add (hb.const_mul _)) (hC.const_mul _),
      MeasureTheory.integral_add ha (hb.const_mul _), integral_const_mul, integral_const_mul]
  rw [eq]
  have d := hasDerivAt_id' (0 : ℝ)
  convert (((((d.const_mul 2).mul_const (∫ z, B z ∂m)).const_add (∫ z, A z ∂m)).add
    ((d.pow 2).mul_const (∫ z, C z ∂m))).div_const (2 * τ)) using 1
  · norm_num [B,m]
    field_simp

private lemma comparisonBounds (ho : IsPowerOptimal μ prev π) (hv : ContDiff ℝ ∞ v)
    (ht : 0 < τ) (ν : ℝ → Law n) (hn : ∀ h, (ν h).law = μ.law.map (shift v h))
    (hz : ν 0 = μ) :
    (∀ h, penalty τ prev (ν h) ≤ comparison τ v π h) ∧
      penalty τ prev (ν 0) = comparison τ v π 0 := by
  constructor
  · intro h
    let T := fun z : E n × E n => (shift v h z.1, z.2)
    have hT : Measurable T :=
      ((shiftCont hv h).measurable.comp measurable_fst).prodMk measurable_snd
    have hc : π.map T ∈ couplings (ν h).law prev.law := by
      obtain ⟨a,b⟩ := mem_couplings_iff.mp ho.1
      apply mem_couplings_iff.mpr
      rw [hn, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_fst hT, Measure.map_map measurable_snd hT,
        ← a, Measure.map_map (shiftCont hv h).measurable measurable_fst]
      exact ⟨rfl,b⟩
    have e : kantorovich (powerCost 2) (ν h).law prev.law ≤ planCost (powerCost 2) (π.map T) :=
      iInf₂_le _ hc
    rw [← wp_rpow (ν h) prev, planCost_power hc, EReal.coe_le_coe_iff,
      ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map hT.aemeasurable
        (couplingMoment one_le_two (ν h).2 prev.2 hc).aestronglyMeasurable] at e
    rw [penalty, wp_symm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [T, Real.rpow_two, dist_eq_norm] using e
  · have e := ho.2
    rw [planCost_power ho.1, ← wp_rpow μ prev, EReal.coe_eq_coe_iff] at e
    rw [hz, penalty, wp_symm]
    simp only [comparison, shift, zero_smul, add_zero]
    congr 1
    simpa only [Real.rpow_two, dist_eq_norm] using e.symm

private lemma energyParts (hp : ∀ x, 0 ≤ V x) (hV : ContDiff ℝ 1 V)
    (hf : freeEnergy V μ.law ≠ ⊤) :
    entropy μ.law ≠ ⊤ ∧ Integrable V (μ.law : Measure (E n)) := by
  have hb : entropy μ.law ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (entropy_lowerBound μ.law μ.2 zero_lt_one)
  have he : potentialIntegral V μ.law =
      ((∫⁻ x, ENNReal.ofReal (V x) ∂(μ.law : Measure (E n))) : EReal) :=
    integral_nonneg_part (Eventually.of_forall fun x => EReal.coe_nonneg.mpr (hp x))
  unfold freeEnergy at hf
  rw [he] at hf
  constructor
  · intro ht
    exact hf (EReal.add_eq_top_iff.mpr (.inl ⟨ht, EReal.coe_ennreal_ne_bot _⟩))
  · refine ⟨hV.continuous.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr (lt_top_iff_ne_top.mpr ?_)⟩
    intro ht
    exact hf (EReal.add_eq_top_iff.mpr (.inr ⟨hb, by rw [ht, EReal.coe_ennreal_top]⟩))

private lemma potentialEq (hV : ContDiff ℝ 1 V) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (hi : Integrable V (μ.law : Measure (E n))) (h : ℝ) :
    potentialIntegral V (μ.law.map (shift v h)) =
      (((∫ x, V (shift v h x) ∂(μ.law : Measure (E n))) : ℝ) : EReal) := by
  have hs := shiftCont hv h
  have hk : HasCompactSupport (V ∘ shift v h - V) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    apply subset_tsupport v
    intro hx0
    exact hx (by simp [shift, hx0])
  have ha : Integrable (V ∘ shift v h - V) (μ.law : Measure (E n)) :=
    ((hV.continuous.comp hs).sub hV.continuous).integrable_of_hasCompactSupport hk
  have hb : Integrable V ((μ.law : Measure (E n)).map (shift v h)) := by
    apply (integrable_map_measure hV.continuous.aestronglyMeasurable hs.aemeasurable).mpr
    simpa only [sub_add_cancel] using ha.add hi
  rw [potentialIntegral, ProbabilityMeasure.toMeasure_map, integral_real hb,
    MeasureTheory.integral_map hs.aemeasurable hV.continuous.aestronglyMeasurable]

theorem stepVariation : stepVariationSpec := by
  intro n V τ prev μ π hp hV ht hstep _ hf ho v hv hc
  obtain ⟨he,hi⟩ := energyParts hp hV hf
  let ν : ℝ → Law n := fun h =>
    ⟨μ.law.map (shift v h), shiftMoment hv hc μ.law μ.2 h⟩
  have hn : ∀ h, (ν h).law = μ.law.map (shift v h) := fun _ => rfl
  have hz : ν 0 = μ := by
    apply Subtype.ext
    change μ.law.map (shift v 0) = μ.law
    rw [show shift v 0 = id by ext; simp [shift]]
    apply Subtype.ext
    exact Measure.map_id
  obtain ⟨hu,heq⟩ := comparisonBounds ho hv ht ν hn hz
  have hq := comparisonDeriv ho hv hc ht
  have hd := variation v hv hc μ.law μ.2 he
  have hvd := potentialDeriv hV hv hc _ hi
  have ep := potentialEq (μ := μ) hV hv hc hi
  let F := fun h => (potentialIntegral V (ν h).law).toReal + (entropy (ν h).law).toReal
  have ev : (fun h => (potentialIntegral V (μ.law.map (shift v h))).toReal) =
      (fun h => ∫ x, V (shift v h x) ∂(μ.law : Measure (E n))) := by
    funext h
    rw [ep, EReal.toReal_coe]
  rw [← ev] at hvd
  have obj : ∀ᶠ h in 𝓝 (0 : ℝ), objective V τ prev (ν h) =
      ((F h + penalty τ prev (ν h) : ℝ) : EReal) := by
    filter_upwards [transport v hv hc] with h hh
    have htop : entropy (ν h).law ≠ ⊤ := by
      rw [hn, (hh μ.law μ.2 he).2.2]
      exact EReal.add_ne_top he (EReal.coe_ne_top _)
    have hbot : entropy (ν h).law ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (entropy_lowerBound _ (ν h).2 zero_lt_one)
    have p : ((potentialIntegral V (ν h).law).toReal : EReal) =
        potentialIntegral V (ν h).law := by
      rw [hn, ep, EReal.toReal_coe]
    unfold objective freeEnergy F
    rw [EReal.coe_add, EReal.coe_add, p, EReal.coe_toReal htop hbot]
    ac_rfl
  have hm : ∀ᶠ h in 𝓝 (0 : ℝ), F 0 + penalty τ prev (ν 0) ≤ F h + penalty τ prev (ν h) := by
    filter_upwards [obj] with h hh
    rw [← EReal.coe_le_coe_iff, ← obj.self_of_nhds, ← hh, hz]
    exact hstep _
  have ans := sandwich (F := F) (P := fun h => penalty τ prev (ν h))
    (hvd.add hd) hq hm hu heq
  exact ⟨hvd, hd, hq, ans.1, ν, hn, hu, heq, ans.2⟩

end A056.OT.JKO
