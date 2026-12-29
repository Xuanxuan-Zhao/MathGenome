import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D03_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
open MeasureTheory Set Filter Real InformationTheory A056.OT
open scoped ENNReal Topology
attribute [local instance] Measure.Subtype.measureSpace
namespace A056.Transport.IntervalEntropy
open IntervalSpec
variable {a b : ℝ}

local instance finiteInterval : IsFiniteMeasure (volume : Measure (Icc a b)) := by
  apply (Measure.isFiniteMeasure_map_iff (f := Subtype.val) measurable_subtype_coe.aemeasurable).mp
  rw [MeasurableSet.map_coe_volume measurableSet_Icc]
  infer_instance

private lemma full (hab : a < b) : (volume : Measure (Icc a b)).IsOpenPosMeasure := by
  constructor
  intro U hU hn
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x,hx⟩ := hn
  have hc : x.val ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact x.property
  have h := _root_.mem_closure_iff.mp hc W hw hx
  rw [← volume_image_subtype_coe measurableSet_Icc]
  apply ne_of_gt
  refine lt_of_lt_of_le ((hw.inter isOpen_Ioo).measure_pos volume h) (measure_mono ?_)
  exact fun y hy => ⟨⟨y,Ioo_subset_Icc_self hy.2⟩, hy.1, rfl⟩

theorem normalization : IntervalSpec.normalization := by
  intro a b hab V hV
  let := full hab
  let : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab.le⟩⟩
  have hi : Integrable (fun x => exp (-V x)) :=
    (Real.continuous_exp.comp hV.neg).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : 0 < partition V := integral_exp_pos hi
  have hp (x) : 0 < exp (-V x) / partition V := div_pos (exp_pos _) hz
  have hac : volume ≪ weightedVolume V :=
    withDensity_absolutelyContinuous' ((Real.continuous_exp.comp hV.neg).measurable.div_const _).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  refine ⟨hz, ⟨?_⟩, hac.isOpenPosMeasure, withDensity_absolutelyContinuous _ _, hac⟩
  rw [weightedVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (Eventually.of_forall fun x => (hp x).le),
    integral_div]
  exact (congrArg ENNReal.ofReal (div_self hz.ne')).trans ENNReal.ofReal_one

section Density
variable {X : Type*} [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ]
  {μ : ProbabilityMeasure X} {p : X → ℝ}

private lemma densityFormula (hp : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (he : σ.withDensity (fun x => ENNReal.ofReal (p x)) = μ.toMeasure) :
    Admissible σ (fun x => ↑(p x * log (p x))) ∧
    entropyAgainst μ σ = OT.integral σ (fun x => ↑(p x * log (p x))) := by
  constructor
  · apply (integral_shift (μ := σ) (b := -1) (hp.mul hp.log).coe_real_ereal ?_).1
    intro x
    apply EReal.coe_le_coe_iff.mpr
    have h := klFun_nonneg (hn x)
    rw [klFun_apply] at h
    change -1 ≤ p x * log (p x)
    linarith [hn x]
  · have ha : μ.toMeasure ≪ σ := he ▸ withDensity_absolutelyContinuous _ _
    obtain ⟨hv, hpos, hvd⟩ := OTEntropy.densityLaw μ σ ha
    have eq := density_unique hv.ennreal_ofReal.aemeasurable hp.ennreal_ofReal.aemeasurable
      (hvd.trans he.symm)
    unfold entropyAgainst
    rw [ite_eq_left ha]
    apply OT.integral_congr_ae
    filter_upwards [eq] with x hx
    have e := congrArg ENNReal.toReal hx
    simp only [ENNReal.toReal_ofReal (hpos x), ENNReal.toReal_ofReal (hn x)] at e
    rw [e]

private lemma logLaw (hp : Measurable p) (hn : ∀ x, 0 ≤ p x)
    (he : σ.withDensity (fun x => ENNReal.ofReal (p x)) = μ.toMeasure) :
    Admissible μ.toMeasure (fun x => ↑(log (p x))) ∧
    entropyAgainst μ σ = OT.integral μ.toMeasure (fun x => ↑(log (p x))) := by
  obtain ⟨ha, hh⟩ := densityFormula hp hn he
  have mass (f : X → ℝ) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ.toMeasure) = ∫⁻ x, ENNReal.ofReal (p x * f x) ∂σ := by
    rw [density_lintegral hp.ennreal_ofReal.aemeasurable he]
    simp only [ENNReal.ofReal_mul (hn _)]
  have neg : (∫⁻ x, (-(↑(log (p x)) : EReal)).toENNReal ∂μ.toMeasure) =
      ∫⁻ x, (-(↑(p x * log (p x)) : EReal)).toENNReal ∂σ := by
    exact (mass fun x => -log (p x)).trans (by simp only [mul_neg]; rfl)
  refine ⟨⟨hp.log.coe_real_ereal, fun _ => EReal.coe_ne_bot _, neg.symm ▸ ha.2.2⟩, ?_⟩
  rw [hh, OT.integral, OT.integral, neg]
  exact congrArg (fun z : ℝ≥0∞ => (z : EReal) - ((∫⁻ x, (-(↑(p x * log (p x)) : EReal)).toENNReal ∂σ) : EReal)) (mass fun x => log (p x)).symm
end Density

theorem entropySplit : IntervalSpec.entropySplit := by
  intro a b hab V hV m μ hm p hp hn he
  obtain ⟨ha,hh⟩ := densityFormula hp hn he
  have hi : Integrable V μ.toMeasure :=
    hV.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hiv : Integrable (fun x => V x * p x) := by
    rw [← he, integrable_withDensity_iff hp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    simpa only [ENNReal.toReal_ofReal (hn _), mul_comm] using hi
  refine ⟨ha, hh, hiv, ?_⟩
  have hz := (normalization hab V hV).1
  let w := fun x => exp (-V x) / partition V
  have hw : Measurable w := (Real.continuous_exp.comp hV.neg).measurable.div_const _
  have hwpos (x) : 0 < w x := div_pos (exp_pos _) hz
  have hu : m.toMeasure.withDensity (fun x => ENNReal.ofReal (p x / w x)) = μ.toMeasure := by
    erw [hm, weightedVolume, ← withDensity_mul _ hw.ennreal_ofReal
      (hp.div hw).ennreal_ofReal, ← he]
    congr 1
    funext x
    rw [Pi.mul_apply, Pi.div_apply, ← ENNReal.ofReal_mul (hwpos x).le, mul_div_cancel₀ _ (hwpos x).ne']
  have hu' := logLaw (hp.div hw) (fun x => div_nonneg (hn x) (hwpos x).le) hu
  obtain ⟨hl,el⟩ := logLaw hp hn he
  have hv : Admissible μ.toMeasure (fun x => ↑(V x)) :=
    ⟨hV.measurable.coe_real_ereal, fun _ => EReal.coe_ne_bot _, hi.neg.lintegral_lt_top⟩
  have hc := integrable_const (μ := μ.toMeasure) (log (partition V))
  have hca : Admissible μ.toMeasure (fun _ => ↑(log (partition V))) :=
    ⟨measurable_const, fun _ => EReal.coe_ne_bot _, hc.neg.lintegral_lt_top⟩
  have eq : (∫ x, V x ∂μ.toMeasure) = ∫ x, V x * p x := by
    rw [density_real_integral hp.ennreal_ofReal.aemeasurable he]
    simp only [ENNReal.toReal_ofReal (hn _), mul_comm]
  have econst := OT.integral_real hc
  rw [integral_const, probReal_univ, one_smul] at econst
  have eV := OT.integral_real hi
  rw [eq] at eV
  obtain ⟨hs, es⟩ := OT.integral_add hl hv
  unfold relativeEntropy
  rw [hu'.2, el, ← eV, ← econst, ← es, ← (OT.integral_add hs hca).2]
  apply OT.integral_congr_ae
  filter_upwards [(density_bounds hp.ennreal_ofReal.aemeasurable he).2] with x hx
  have hpx := ENNReal.ofReal_pos.mp hx.1
  rw [Pi.div_apply, log_div hpx.ne' (hwpos x).ne',
    ← EReal.coe_add, ← EReal.coe_add]
  unfold w
  rw [log_div (exp_pos _).ne' hz.ne', log_exp]
  congr 1
  ring

private lemma ambientDensity (μ : Laws a b) (hμ : μ.law.toMeasure ≪ volume) :
    ∃ u : ℝ → ℝ≥0∞, Measurable u ∧ volume.withDensity u = intervalLaw μ.law.toMeasure ∧
    ∀ᵐ x ∂μ.law.toMeasure, (u x.val).toReal = entropyDensity μ.law volume x := by
  let i : Icc a b → ℝ := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe measurableSet_Icc
  let r := (μ.law.toMeasure.map i).rnDeriv (volume.map i)
  have hr : Measurable r := Measure.measurable_rnDeriv _ _
  refine ⟨(Icc a b).indicator r, hr.indicator measurableSet_Icc, ?_, ?_⟩
  · rw [withDensity_indicator measurableSet_Icc, ← MeasurableSet.map_coe_volume measurableSet_Icc]
    exact Measure.withDensity_rnDeriv_eq _ _ (hμ.map hi.measurable)
  · filter_upwards [hμ.ae_eq (hi.rnDeriv_map μ.law.toMeasure volume)] with x hx
    rw [indicator_of_mem x.property]
    exact congrArg ENNReal.toReal hx

private lemma derivInfo (μ : Laws a b) (hμ : μ.law.toMeasure ≪ volume) :
    ∀ᵐ s ∂uniform01, DifferentiableAt ℝ (Q μ) s ∧ 0 < deriv (Q μ) s := by
  let : IsProbabilityMeasure (intervalLaw μ.law.toMeasure) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  obtain ⟨u,hu,he,_⟩ := ambientDensity μ hμ
  filter_upwards [quantile_derivative _ u hu.aemeasurable he] with s hs
  refine ⟨hs.1, ?_⟩
  exact pos_of_mul_pos_right (hs.2.symm ▸ zero_lt_one : 0 < (u (Q μ s)).toReal * deriv (Q μ) s)
    ENNReal.toReal_nonneg

private def cost (μ : Laws a b) (s : ℝ) := -log (deriv (Q μ) s)

private lemma costMeas (μ : Laws a b) : Measurable (cost μ) :=
  (measurable_deriv (Q μ)).log.neg

theorem quantileEntropy : IntervalSpec.quantileEntropy := by
  intro a b _ μ hμ
  let : IsProbabilityMeasure (intervalLaw μ.law.toMeasure) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  obtain ⟨u,hu,he,hx⟩ := ambientDensity μ hμ
  obtain ⟨hp,hn,hd⟩ := OTEntropy.densityLaw μ.law volume hμ
  obtain ⟨ha,hh⟩ := logLaw hp hn hd
  let g := fun x => log (u x).toReal
  have hg : Measurable g := hu.ennreal_toReal.log
  have hq : Measurable (Q μ) := measurable_quantile _
  have heq : cost μ =ᵐ[uniform01] g ∘ Q μ := by
    filter_upwards [quantile_derivative _ u hu.aemeasurable he] with s hs
    have e : (u (Q μ s)).toReal * deriv (Q μ) s = 1 := hs.2
    have ez := mul_ne_zero_iff.mp (e.trans_ne one_ne_zero)
    have l := log_mul ez.1 ez.2
    rw [e, log_one] at l
    change -log (deriv (Q μ) s) = log (u (Q μ s)).toReal
    linarith
  have mass (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ s, f (cost μ s) ∂uniform01) =
        ∫⁻ x, f (log (entropyDensity μ.law volume x)) ∂μ.law.toMeasure := by
    calc
      _ = ∫⁻ s, f (g (Q μ s)) ∂uniform01 :=
        lintegral_congr_ae (heq.mono fun _ e => congrArg f e)
      _ = ∫⁻ x, f (g x) ∂intervalLaw μ.law.toMeasure := by
        have eq : uniform01.map (Q μ) = intervalLaw μ.law.toMeasure := map_quantile _
        erw [← eq, lintegral_map (hf.comp hg) hq]
        rfl
      _ = _ := by
        erw [intervalLaw, lintegral_map (hf.comp hg) measurable_subtype_coe]
        exact lintegral_congr_ae (hx.mono fun _ e => congrArg (fun z => f (log z)) e)
  have neg := mass (fun z => (-(z : EReal)).toENNReal)
    measurable_id.coe_real_ereal.neg.ereal_toENNReal
  have pos := mass (fun z => (z : EReal).toENNReal) measurable_id.coe_real_ereal.ereal_toENNReal
  refine ⟨⟨(costMeas μ).coe_real_ereal, fun _ => EReal.coe_ne_bot _, neg.trans_lt ha.2.2⟩, ?_⟩
  rw [hh]
  exact congrArg₂ (fun x y : ℝ≥0∞ => (x : EReal) - (y : EReal)) pos.symm neg.symm

private lemma finiteAC (μ : Laws a b) (h : entropyAgainst μ.law volume ≠ ⊤) :
    μ.law.toMeasure ≪ volume := by
  by_contra h'
  exact h (by simp [entropyAgainst, h'])

private lemma finiteCost (hab : a < b) (μ : Laws a b) (h : entropyAgainst μ.law volume ≠ ⊤) :
    Integrable (cost μ) uniform01 := by
  obtain ⟨ha,he⟩ := quantileEntropy hab μ (finiteAC μ h)
  have hn : (∫⁻ s, ENNReal.ofReal (-cost μ s) ∂uniform01) < ∞ := ha.2.2
  have hp : (∫⁻ s, ENNReal.ofReal (cost μ s) ∂uniform01) < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    apply h
    rw [he]
    change ((∫⁻ s, ENNReal.ofReal (cost μ s) ∂uniform01) : EReal) -
      ((∫⁻ s, ENNReal.ofReal (-cost μ s) ∂uniform01) : EReal) = ⊤
    rw [e, EReal.coe_ennreal_top, EReal.top_sub (mt EReal.coe_ennreal_eq_top_iff.mp hn.ne)]
  refine ⟨(costMeas μ).aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.mpr ⟨hp,hn⟩)
  rw [← lintegral_add_left (costMeas μ).ennreal_ofReal]
  apply lintegral_mono
  intro s
  dsimp only
  rw [Real.norm_eq_abs, abs_eq_max_neg, ENNReal.ofReal_max]
  exact max_le le_self_add le_add_self

private lemma interpolatedAC (hab : a < b) (μ ν : Laws a b) {γ} (hg : Geodesic μ ν γ)
    (hμ : μ.law.toMeasure ≪ volume) (hν : ν.law.toMeasure ≪ volume) (t) :
    (γ t).law.toMeasure ≪ volume := by
  have ac (ρ : Laws a b) (h : ρ.law.toMeasure ≪ volume) : intervalLaw ρ.law.toMeasure ≪ volume := by
    obtain ⟨u,_,he,_⟩ := ambientDensity ρ h
    rw [← he]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨u,_,he⟩ := (compactIntervalQuantiles.2 hab.le μ ν γ hg (ac μ hμ) (ac ν hν) t).1
  intro s hs
  apply measure_mono_null (subset_preimage_image (Subtype.val : Icc a b → ℝ) s)
    (Measure.preimage_null_of_map_null measurable_subtype_coe.aemeasurable ?_)
  change intervalLaw (γ t).law.toMeasure _ = 0
  rw [← he]
  apply withDensity_absolutelyContinuous
  rw [volume_image_subtype_coe measurableSet_Icc, hs]

private lemma costBound (hab : a < b) (μ ν : Laws a b) {γ} (hg : Geodesic μ ν γ)
    (hμ : μ.law.toMeasure ≪ volume) (hν : ν.law.toMeasure ≪ volume) (t) :
    ∀ᵐ s ∂uniform01, cost (γ t) s ≤ (1-t.val)*cost μ s + t.val*cost ν s := by
  obtain ⟨δ,_,hu,_,hi⟩ := (A056.Transport.intervalGeodesic a b hab.le).2.2.2 μ ν
  rw [hu γ hg]
  filter_upwards [derivInfo μ hμ, derivInfo ν hν,
    show ∀ᵐ s ∂uniform01, s ∈ Ioo (0 : ℝ) 1 from ae_restrict_mem measurableSet_Ioo]
    with s hs hr hmem
  have eq : Q (δ t) =ᶠ[𝓝 s] fun u => (1-t.val)*Q μ u + t.val*Q ν u := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with u hu' using (hi t).2 u hu'
  have hd := (((hs.1.hasDerivAt.const_mul (1-t.val)).add
    (hr.1.hasDerivAt.const_mul t.val)).congr_of_eventuallyEq eq).deriv
  have l := strictConcaveOn_log_Ioi.concaveOn.2 (show deriv (Q μ) s ∈ Ioi (0 : ℝ) from hs.2)
    (show deriv (Q ν) s ∈ Ioi (0 : ℝ) from hr.2) (sub_nonneg.mpr t.property.2)
    t.property.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at l
  unfold cost
  rw [hd, mul_neg, mul_neg, ← neg_add]
  exact neg_le_neg l

theorem entropyConvex : IntervalSpec.entropyConvex := by
  intro a b hab μ ν γ hg hμ hν t
  have hm := finiteAC μ hμ
  have hn := finiteAC ν hν
  have h₀ := finiteCost hab μ hμ
  have h₁ := finiteCost hab ν hν
  have hleft := h₀.const_mul (1-t.val)
  have hright := h₁.const_mul t.val
  have eq := OT.integral_real (hleft.add hright)
  simp only [Pi.add_apply] at eq
  rw [integral_add hleft hright, integral_const_mul, integral_const_mul,
    EReal.coe_add, EReal.coe_mul, EReal.coe_mul] at eq
  rw [(quantileEntropy hab _ (interpolatedAC hab μ ν hg hm hn t)).2,
    (quantileEntropy hab μ hm).2, (quantileEntropy hab ν hn).2]
  change OT.integral uniform01 (fun s => ↑(cost (γ t) s)) ≤
    (↑(1-t.val) : EReal) * OT.integral uniform01 (fun s => ↑(cost μ s)) +
    (↑t.val : EReal) * OT.integral uniform01 (fun s => ↑(cost ν s))
  rw [OT.integral_real h₀, OT.integral_real h₁, ← eq]
  apply OT.integral_mono_ae
  filter_upwards [costBound hab μ ν hg hm hn t] with s hs using EReal.coe_le_coe_iff.mpr hs

/-- The finite relative entropy hypothesis in the displacement condition
supplies the Lebesgue entropy hypothesis of `entropyConvex`. -/
theorem finiteOfRelative (hab : a < b) {V : Icc a b → ℝ} (hV : Continuous V)
    {m μ : ProbabilityMeasure (Icc a b)} (hm : m.toMeasure = weightedVolume V)
    (h : relativeEntropy μ m ≠ ⊤) : entropyAgainst μ volume ≠ ⊤ := by
  have hac : μ.toMeasure ≪ m.toMeasure := by
    by_contra he
    exact h (by simp [relativeEntropy, entropyAgainst, he])
  have hm' : m.toMeasure ≪ volume := hm.symm ▸ (normalization hab V hV).2.2.2.1
  obtain ⟨hp, hn, he⟩ := OTEntropy.densityLaw μ volume (hac.trans hm')
  have eq := (entropySplit hab V hV m μ hm _ hp hn he).2.2.2
  intro ht
  apply h
  rw [eq, ht, EReal.top_add_coe, EReal.top_add_coe]

end A056.Transport.IntervalEntropy
