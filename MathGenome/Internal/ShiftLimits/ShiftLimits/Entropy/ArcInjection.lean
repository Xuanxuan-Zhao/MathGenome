import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FiniteFourier
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Entropy.ArcInjection
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

abbrev arcWordHitProbability := @ArcInjectionSpec.arcWordHitProbability
abbrev arcFourierFactor := ArcInjectionSpec.arcFourierFactor

local notation "haar" => (circleHaar : Measure Circle)

open private haar_isHaar continuous_circleExp circleExp_measurePreserving
  measurableSet_halfOpenArc measurableSet_translatedArc mem_translatedArc_iff
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcContinuity
attribute [local instance] haar_isHaar

private theorem circleExp_zpow (t : ℝ) (k : ℤ) :
    circleExp t ^ k = circleExp ((k : ℝ) * t) := by
  unfold circleExp ProcessSpec.circleExp
  rw [← Circle.exp_zsmul]
  congr 1
  simp only [zsmul_eq_mul]
  ring

theorem arcFourierFactor_norm : ArcInjectionSpec.arcFourierFactorNormStatement := by
  intro α hα k
  by_cases hk : k = 0
  · subst k
    simp [ArcInjectionSpec.arcFourierFactor, ProcessSpec.circleExp,
      abs_of_pos hα.2.1]
  · let c : ℂ := (2 * Real.pi * -(k : ℝ) : ℝ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
          (neg_ne_zero.mpr (by exact_mod_cast hk)))
    have hf (t : ℝ) : (↑(circleExp (-(k : ℝ) * t)) : ℂ) = Complex.exp (c * t) := by
      unfold circleExp ProcessSpec.circleExp
      rw [Circle.coe_exp]
      congr 1
      dsimp [c]
      push_cast
      ring
    have harg : c * (α : ℂ) = Complex.I * (- (2 * (Real.pi * (k : ℝ) * α)) : ℝ) := by
      dsimp [c]
      push_cast
      ring
    have hhalf : (-(2 * (Real.pi * (k : ℝ) * α))) / 2 =
        -(Real.pi * (k : ℝ) * α) := by ring
    unfold ArcInjectionSpec.arcFourierFactor
    simp_rw [hf]
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div, harg,
      Complex.norm_exp_I_mul_ofReal_sub_one, hhalf, Real.sin_neg, ite_eq_right hk]
    simp only [c, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    rw [mul_assoc (2 : ℝ) Real.pi |(k : ℝ)|, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem arcFourierFactor_ne_zero {α : ℝ} (hα : IsArcLength α) (k : ℤ) :
    arcFourierFactor α k ≠ 0 := by
  apply norm_pos_iff.mp
  rw [arcFourierFactor_norm α hα k]
  split_ifs with hk
  · exact hα.2.1
  · apply div_pos _ (mul_pos Real.pi_pos (abs_pos.mpr (by exact_mod_cast hk)))
    apply abs_pos.mpr
    intro hs
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    have he : (n : ℝ) = (k : ℝ) * α := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      calc
        Real.pi * (n : ℝ) = (n : ℝ) * Real.pi := mul_comm _ _
        _ = Real.pi * (k : ℝ) * α := hn
        _ = Real.pi * ((k : ℝ) * α) := mul_assoc _ _ _
    exact ((irrational_intCast_mul_iff.mpr ⟨hk, hα.1⟩).ne_int n) he.symm

private theorem arcFourierFactor_eq_setIntegral {α : ℝ} (hα : IsArcLength α) (k : ℤ) :
    (∫ v in halfOpenArc α, (↑(v ^ (-k)) : ℂ) ∂haar) = arcFourierFactor α k := by
  let D : Set ℝ := Ioc (-1 / 4) (-1 / 4 + 1)
  have hsub : Ico (0 : ℝ) α ⊆ D := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, hα.2.2]⟩
  have hinj : InjOn circleExp D := by
    intro x hx y hy hxy
    have heq (t : ℝ) : circleExp t = AddCircle.toCircle (t : UnitAddCircle) := by
      simp [ProcessSpec.circleExp, AddCircle.toCircle_apply_mk]
    simp_rw [heq] at hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc hx hy).mp
      (AddCircle.injective_toCircle one_ne_zero hxy)
  have hpre : circleExp ⁻¹' halfOpenArc α ∩ D = Ico 0 α := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      exact hinj (hsub hy) hx hyx ▸ hy
    · intro hx
      exact ⟨mem_image_of_mem _ hx, hsub hx⟩
  have hp := circleExp_measurePreserving.restrict_preimage (measurableSet_halfOpenArc hα.2.1)
  have hm : Continuous (fun v : Circle => (↑(v ^ (-k)) : ℂ)) :=
    continuous_subtype_val.comp (continuous_id.zpow _)
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.measurable.aestronglyMeasurable]
  change (∫ v, _ ∂((volume.restrict D).restrict (circleExp ⁻¹' halfOpenArc α))) = _
  rw [Measure.restrict_restrict ((measurableSet_halfOpenArc hα.2.1).preimage
    continuous_circleExp.measurable), hpre]
  simp only [circleExp_zpow, Int.cast_neg]
  change _ = ∫ t in (0 : ℝ)..α, (↑(circleExp (-(k : ℝ) * t)) : ℂ)
  rw [intervalIntegral.integral_of_le hα.2.1.le, integral_Ico_eq_integral_Ioc]

private theorem integral_arcCharacter {α : ℝ} (hα : IsArcLength α) (z : Circle) (k : ℤ) :
    (∫ u, {u : Circle | z ∈ translatedArc α u}.indicator
      (fun v => (↑(v ^ k) : ℂ)) u ∂haar) =
    (↑(z ^ k) : ℂ) * arcFourierFactor α k := by
  let e := MeasurableEquiv.divLeft z
  have hp : MeasurePreserving e haar haar := Measure.measurePreserving_div_left haar z
  have heq (u : Circle) : z ∈ translatedArc α u ↔ e u ∈ halfOpenArc α := by
    change z ∈ translatedArc α u ↔ z / u ∈ halfOpenArc α
    rw [mem_translatedArc_iff, div_eq_mul_inv, mul_comm z]
  have hval (u : Circle) : (↑(u ^ k) : ℂ) =
      (↑(z ^ k) : ℂ) * (↑((e u) ^ (-k)) : ℂ) := by
    change (↑(u ^ k) : ℂ) = (↑(z ^ k) : ℂ) * (↑((z / u) ^ (-k)) : ℂ)
    rw [← Circle.coe_mul, zpow_neg, ← inv_zpow, inv_div, div_zpow]
    congr 1
    simp [div_eq_mul_inv]
    rfl
  have hind (u : Circle) : {u : Circle | z ∈ translatedArc α u}.indicator
      (fun v => (↑(v ^ k) : ℂ)) u =
      (↑(z ^ k) : ℂ) * (halfOpenArc α).indicator (fun v => (↑(v ^ (-k)) : ℂ)) (e u) := by
    by_cases h : z ∈ translatedArc α u
    · rw [indicator_of_mem (show u ∈ {u : Circle | z ∈ translatedArc α u} from h),
        indicator_of_mem ((heq u).mp h)]
      exact hval u
    · rw [indicator_of_notMem (show u ∉ {u : Circle | z ∈ translatedArc α u} from h),
        indicator_of_notMem (mt (heq u).mpr h), mul_zero]
  simp_rw [hind]
  rw [integral_const_mul, hp.integral_comp', integral_indicator (measurableSet_halfOpenArc hα.2.1),
    arcFourierFactor_eq_setIntegral hα]

theorem arcWordHit_fourier : ArcInjectionSpec.arcWordHitFourierStatement := by
  intro α hα m μ a
  let W := Fin m → Circle
  let S : Set (W × W) := {p | ∀ i, p.2 i ∈ translatedArc α (p.1 i)}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : W × W | ∀ i, p.2 i ∈ translatedArc α (p.1 i)}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    change MeasurableSet ((fun p : W × W => (p.1 i, p.2 i)) ⁻¹'
      {q : Circle × Circle | q.2 ∈ translatedArc α q.1})
    exact (measurable_arc_hit α hα).preimage
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have : IsProbabilityMeasure (arcWordHaar m) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin m => haar))
    infer_instance
  let f : W → W → ℂ :=
    fun u x => S.indicator (fun p => finiteCircleMonomial a p.1) (u, x)
  have hnorm (u : W) : ‖finiteCircleMonomial a u‖ = 1 := by
    rw [finiteCircleMonomial_apply]
    simp [circleMonomial, MomentsSpec.circleMonomial, norm_prod, ← Circle.coe_zpow]
  have hf : Integrable (Function.uncurry f) ((arcWordHaar m).prod (μ : Measure W)) := by
    apply Integrable.of_bound
      (((finiteCircleMonomial a).continuous.measurable.comp measurable_fst).indicator
        hS).aestronglyMeasurable 1
    exact Eventually.of_forall fun p => by
      change ‖S.indicator (fun q => finiteCircleMonomial a q.1) p‖ ≤ 1
      by_cases h : p ∈ S
      · rw [indicator_of_mem h, hnorm]
      · rw [indicator_of_notMem h, norm_zero]
        exact zero_le_one
  have hu (u : W) : (∫ x, f u x ∂(μ : Measure W)) =
      (arcWordHitProbability α μ u : ℂ) * finiteCircleMonomial a u := by
    let T : Set W := (fun x : W => (u, x)) ⁻¹' S
    have hT : MeasurableSet T := hS.preimage (measurable_const.prodMk measurable_id)
    change (∫ x, T.indicator (fun _ => finiteCircleMonomial a u) x ∂(μ : Measure W)) = _
    rw [integral_indicator_const _ hT]
    rfl
  have hx (x : W) : (∫ u, f u x ∂arcWordHaar m) =
      finiteCircleMonomial a x * ∏ i, arcFourierFactor α (a i) := by
    let g (i : Fin m) (v : Circle) : ℂ :=
      {v : Circle | x i ∈ translatedArc α v}.indicator (fun y => ↑(y ^ a i)) v
    have hprod (u : W) : f u x = ∏ i, g i (u i) := by
      by_cases h : (u, x) ∈ S
      · change ∀ i, x i ∈ translatedArc α (u i) at h
        rw [show f u x = finiteCircleMonomial a u from indicator_of_mem
          (show (u, x) ∈ S from h) _, finiteCircleMonomial_apply]
        apply Finset.prod_congr rfl
        intro i _
        change _ = {v : Circle | x i ∈ translatedArc α v}.indicator
          (fun y => (↑(y ^ a i) : ℂ)) (u i)
        rw [indicator_of_mem (show u i ∈ {v : Circle | x i ∈ translatedArc α v} from h i)]
        exact (Circle.coe_zpow _ _).symm
      · change ¬ ∀ i, x i ∈ translatedArc α (u i) at h
        obtain ⟨i, hi⟩ := not_forall.mp h
        rw [show f u x = 0 from indicator_of_notMem (show (u, x) ∉ S from h) _]
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (indicator_of_notMem (show u i ∉ {v : Circle | x i ∈ translatedArc α v} from hi) _)).symm
    simp_rw [hprod]
    change (∫ u, ∏ i, g i (u i) ∂Measure.pi (fun _ : Fin m => haar)) = _
    rw [integral_fintype_prod_eq_prod]
    have hg (i : Fin m) : (∫ v, g i v ∂haar) =
        (↑(x i ^ a i) : ℂ) * arcFourierFactor α (a i) :=
      integral_arcCharacter hα (x i) (a i)
    simp_rw [hg, Finset.prod_mul_distrib, Circle.coe_zpow, finiteCircleMonomial_apply]
    rfl
  change (∫ u, (arcWordHitProbability α μ u : ℂ) * finiteCircleMonomial a u ∂arcWordHaar m) =
    (∫ x, finiteCircleMonomial a x ∂(μ : Measure W)) * ∏ i, arcFourierFactor α (a i)
  simp_rw [← hu]
  rw [integral_integral_swap hf]
  exact (integral_congr_ae (Eventually.of_forall hx)).trans (integral_mul_const _ _)

theorem arcWordHit_injective : ArcInjectionSpec.arcWordHitInjectiveStatement := by
  intro α hα m μ ν h
  apply (finiteLaw_eq_iff_moments μ ν).2
  intro a
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ =>
    arcFourierFactor_ne_zero hα (a i))
  change FiniteFourierSpec.moment μ a * _ = FiniteFourierSpec.moment ν a * _
  rw [← arcWordHit_fourier α hα, ← arcWordHit_fourier α hα]
  exact integral_congr_ae (h.mono fun u hu => by dsimp only; rw [hu])

theorem arcProbability_injective : ArcInjectionSpec.arcProbabilityInjectiveStatement := by
  intro α hα μ ν h
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => Circle)
  have hp : MeasurePreserving e (arcWordHaar 1) haar :=
    measurePreserving_piUnique (fun _ : Fin 1 => haar)
  have he (ρ : ProbabilityMeasure Circle) (u : Fin 1 → Circle) :
      arcWordHitProbability α (ρ.map e.symm) u = arcProbability α ρ (e u) := by
    have hs : MeasurableSet {x : Fin 1 → Circle | ∀ i, x i ∈ translatedArc α (u i)} :=
      by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i =>
          (measurableSet_translatedArc hα (u i)).preimage (measurable_pi_apply i)
    change ((ρ.map e.symm : Measure (Fin 1 → Circle)) _).toReal = _
    rw [ρ.map_apply' e.symm.measurable.aemeasurable hs]
    congr 2
    ext x
    change (∀ i : Fin 1, x ∈ translatedArc α (u i)) ↔ x ∈ translatedArc α (u default)
    exact ⟨fun hx => hx _, fun hx i => Subsingleton.elim default i ▸ hx⟩
  have hmap : μ.map e.symm = ν.map e.symm := by
    apply arcWordHit_injective α hα
    filter_upwards [hp.quasiMeasurePreserving.ae_eq_comp h] with u hu
    exact (he μ u).trans (hu.trans (he ν u).symm)
  have hproj := congrArg (fun ρ : ProbabilityMeasure (Fin 1 → Circle) =>
    (ρ : Measure (Fin 1 → Circle)).map e) hmap
  apply Subtype.ext
  change (μ : Measure Circle) = (ν : Measure Circle)
  change ((μ : Measure Circle).map e.symm).map e =
    ((ν : Measure Circle).map e.symm).map e at hproj
  simpa only [e.map_map_symm] using hproj

private def arcProbabilityLp (α : ℝ) (hα : IsArcLength α) (μ : ProbabilityMeasure Circle) :
    Lp ℝ 2 haar :=
  (arc_probability_memLp α hα μ).toLp (arcProbability α μ)

private theorem arcProbabilityLp_injective (α : ℝ) (hα : IsArcLength α) :
    Function.Injective (arcProbabilityLp α hα) := by
  intro μ ν h
  apply arcProbability_injective α hα
  have hμ := (arc_probability_memLp α hα μ).coeFn_toLp
  have hν := (arc_probability_memLp α hα ν).coeFn_toLp
  change (arcProbabilityLp α hα μ : Circle → ℝ) =ᵐ[haar] arcProbability α μ at hμ
  change (arcProbabilityLp α hα ν : Circle → ℝ) =ᵐ[haar] arcProbability α ν at hν
  exact hμ.symm.trans (h ▸ hν)

private theorem dist_arcProbabilityLp (α : ℝ) (hα : IsArcLength α)
    (μ ν : ProbabilityMeasure Circle) :
    dist (arcProbabilityLp α hα μ) (arcProbabilityLp α hα ν) = arcDistance α μ ν := by
  let f := arcProbability α μ
  let g := arcProbability α ν
  have hf : MemLp f 2 haar := arc_probability_memLp α hα μ
  have hg : MemLp g 2 haar := arc_probability_memLp α hα ν
  change dist (hf.toLp f) (hg.toLp g) = _
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp,
    (hf.sub hg).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  have hn : (∫ x, (f x - g x) ^ 2 ∂haar) ≥ 0 := integral_nonneg fun _ => sq_nonneg _
  simp only [ENNReal.toReal_ofNat, Pi.sub_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)]
  change _ = Real.sqrt (∫ x, (f x - g x) ^ 2 ∂haar)
  rw [Real.sqrt_eq_rpow, one_div]

theorem arcDistance_metric : ArcInjectionSpec.arcDistanceMetricStatement := by
  intro α hα
  simp_rw [← dist_arcProbabilityLp α hα]
  exact ⟨fun _ _ => dist_nonneg, fun _ _ => dist_eq_zero.trans
    (arcProbabilityLp_injective α hα).eq_iff, fun _ _ => dist_comm _ _,
    fun _ _ _ => dist_triangle _ _ _⟩

theorem arcDistance_weakConverges : ArcInjectionSpec.arcDistanceWeakConvergenceStatement := by
  intro α hα ι l μs μ
  have hc : Continuous (arcProbabilityLp α hα) := continuous_arc_probability_toLp α hα
  have he := (hc.isClosedEmbedding (arcProbabilityLp_injective α hα)).isEmbedding
  change Tendsto μs l (𝓝 μ) ↔ _
  rw [he.tendsto_nhds_iff, tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_apply, dist_arcProbabilityLp]

private theorem arcProbability_rotate {α : ℝ} (hα : IsArcLength α) (v : Circle)
    (μ : ProbabilityMeasure Circle) (u : Circle) :
    arcProbability α (rotateLaw v μ) u = arcProbability α μ (v⁻¹ * u) := by
  change ((rotateLaw v μ : Measure Circle) (translatedArc α u)).toReal = _
  have hmap := μ.map_apply' (f := fun z : Circle => v * z)
    (measurable_const.mul measurable_id).aemeasurable (measurableSet_translatedArc hα u)
  change ((rotateLaw v μ : Measure Circle) (translatedArc α u)).toReal =
    ((μ : Measure Circle) (translatedArc α (v⁻¹ * u))).toReal
  rw [show (rotateLaw v μ : Measure Circle) = (μ.map (fun z => v * z) : Measure Circle) from rfl,
    hmap]
  congr 2
  ext z
  change v * z ∈ translatedArc α u ↔ z ∈ translatedArc α (v⁻¹ * u)
  simp only [mem_translatedArc_iff, mul_inv_rev, inv_inv, mul_assoc]

theorem arcDistance_rotate : ArcInjectionSpec.arcDistanceRotateStatement := by
  intro α hα v μ ν
  let e := MeasurableEquiv.mulLeft v⁻¹
  have hp : MeasurePreserving e haar haar := measurePreserving_mul_left haar v⁻¹
  change Real.sqrt (∫ u, (arcProbability α (rotateLaw v μ) u -
    arcProbability α (rotateLaw v ν) u) ^ 2 ∂haar) =
    Real.sqrt (∫ u, (arcProbability α μ u - arcProbability α ν u) ^ 2 ∂haar)
  simp_rw [arcProbability_rotate hα]
  congr 1
  exact hp.integral_comp' (fun u => (arcProbability α μ u - arcProbability α ν u) ^ 2)

end

end ShiftLimits
