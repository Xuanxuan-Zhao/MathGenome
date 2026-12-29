import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPerturbation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEuclideanArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness

open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal NNReal Polynomial
noncomputable section
namespace A056.OT.Perturbation
variable {d : ℕ} {v : E d → E d}

private abbrev EndE (n : ℕ) := E n →L[ℝ] E n
private def D (A : EndE d) := LinearMap.det (LinearMap.id + A.toLinearMap)
private def T (A : EndE d) := LinearMap.trace ℝ (E d) A.toLinearMap

@[simp] private lemma D_zero : D (0 : EndE d) = 1 := by simp [D]

private lemma analyticD (A : EndE d) : AnalyticAt ℝ D A := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have entry (i j : Fin d) : AnalyticAt ℝ
      (fun B : EndE d => LinearMap.toMatrix b b B.toLinearMap i j) A := by
    let L : EndE d →ₗ[ℝ] ℝ :=
      { toFun := fun B => LinearMap.toMatrix b b B.toLinearMap i j
        map_add' := by intros; simp
        map_smul' := by intros; simp }
    exact L.toContinuousLinearMap.analyticAt A
  unfold D
  simp_rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id, Matrix.det_apply',
    Matrix.add_apply]
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.add (entry _ _))

open Polynomial in
private lemma line (A : EndE d) :
    HasDerivAt (fun t : ℝ => log (D (t • A))) (T A) 0 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let M := LinearMap.toMatrix b b A.toLinearMap
  let p := (1 + (X : ℝ[X]) • M.map C).det
  have e (t : ℝ) : D (t • A) = p.eval t := by
    change _ = evalRingHom t (1 + (X : ℝ[X]) • M.map C).det
    rw [RingHom.map_det, map_add, map_one]
    unfold D
    rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id]
    congr 2
    ext i j
    simp [M, RingHom.mapMatrix_apply]
    exact mul_comm _ _
  have h : HasDerivAt (fun t : ℝ => D (t • A)) (T A) 0 := by
    simp_rw [e, T, LinearMap.trace_eq_matrix_trace ℝ b]
    rw [← Matrix.derivative_det_one_add_X_smul]
    exact p.hasDerivAt 0
  have hz : D ((0 : ℝ) • A) = 1 := congrArg D (zero_smul ℝ A) |>.trans D_zero
  simpa only [hz, div_one] using h.log (show D ((0 : ℝ) • A) ≠ 0 from ne_of_eq_of_ne hz one_ne_zero)

private lemma expansion (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ A : EndE n in 𝓝 0, 0 < D A ∧
      |log (D A) - T A| ≤ C * ‖A‖ ^ 2 := by
  have hd := analyticD (0 : EndE n)
  obtain ⟨p,hp⟩ := (analyticAt_log (show 0 < D (0 : EndE n) by simp)).comp hd
  obtain ⟨C,hC,h⟩ := (hp.isBigO_sub_partialSum_pow 2).exists_nonneg
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound, hd.continuousAt.eventually (Ioi_mem_nhds (show 0 < D (0 : EndE n) by simp))]
    with A ha hpos
  have der : HasDerivAt (fun t : ℝ => t • A) A 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const A
  have hf := hp.hasFDerivAt
  rw [← zero_smul ℝ A] at hf
  have he : p 1 (fun _ => A) = T A :=
    (HasFDerivAt.comp_hasDerivAt (l := log ∘ (D (d := n))) (f := fun t : ℝ => t • A) 0 hf der).unique (line A)
  refine ⟨hpos, ?_⟩
  simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp.coeff_zero, he,
    Real.norm_eq_abs] using ha

private lemma shiftDeriv (hv : ContDiff ℝ ∞ v) (h : ℝ) (x : E d) :
    HasFDerivAt (shift v h) (ContinuousLinearMap.id ℝ (E d) + h • fderiv ℝ v x) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).add (((hv.differentiable (by simp)) x).hasFDerivAt.const_smul h)

private lemma homeo (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∃ e : E d ≃ₜ E d, ⇑e = shift v h := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hv (by simp)
  have small : ∀ᶠ h in 𝓝 (0 : ℝ), ‖h‖ * (K : ℝ) < 1 :=
    (continuousAt_id.norm.mul continuousAt_const).eventually
      (Iio_mem_nhds (by simp))
  filter_upwards [small] with h hh
  let L := ContinuousLinearEquiv.refl ℝ (E d)
  have ha : ApproximatesLinearOn (shift v h) (L : EndE d) univ (‖h‖₊ * K) := by
    intro x _ y _
    change ‖x + h • v x - (y + h • v y) - (x - y)‖ ≤ _
    rw [show x + h • v x - (y + h • v y) - (x - y) = h • (v x - v y) by
          rw [smul_sub]; abel, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [dist_eq_norm] using hK.dist_le_mul x y
  have hb : Subsingleton (E d) ∨ ‖h‖₊ * K < ‖(L.symm : EndE d)‖₊⁻¹ := by
    cases subsingleton_or_nontrivial (E d) with
    | inl hs => exact Or.inl hs
    | inr hn =>
      right
      change _ < ‖ContinuousLinearMap.id ℝ (E d)‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id, inv_one]
      exact_mod_cast hh
  exact ⟨ha.toHomeomorph _ hb, rfl⟩

theorem geometry : geometrySpec := by
  intro n v hv hc
  obtain ⟨C,hC,he⟩ := expansion n
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hv.continuous_fderiv (by simp))
  have hs : ∀ᶠ h in 𝓝 (0 : ℝ), ‖h‖ * B < r :=
    (show Continuous (fun h : ℝ => ‖h‖ * B) by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (by simpa using hr))
  refine ⟨C * B^2, by positivity, ?_⟩
  filter_upwards [hs, homeo hv hc] with h hh hh'
  have bounds (x : E n) : 0 < jac v h x ∧
      |log (jac v h x) - h * divField v x| ≤ C * B ^ 2 * h ^ 2 := by
    have b : ‖h • fderiv ℝ v x‖ ≤ ‖h‖ * B := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
    obtain ⟨hp,hq⟩ := hr' (y := h • fderiv ℝ v x) (by rw [dist_zero_right]; exact b.trans_lt hh)
    refine ⟨hp, ?_⟩
    have eq : T (h • fderiv ℝ v x) = h * divField v x := by simp [T, divField]
    rw [eq] at hq
    refine hq.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b 2) hC).trans ?_)
    rw [mul_pow, Real.norm_eq_abs, sq_abs]
    exact le_of_eq (by ring)
  obtain ⟨e,he⟩ := hh'
  have hd : ContDiff ℝ ∞ (⇑e : E n → E n) := by
    rw [he]
    exact contDiff_id.add ((contDiff_const (c := h)).smul hv)
  refine ⟨⟨e,he,hd,contDiff_iff_contDiffAt.mpr fun y => ?_⟩, bounds⟩
  let x := e.symm y
  let L := (LinearMap.equivOfDetNeZero
    (LinearMap.id + h • (fderiv ℝ v x).toLinearMap) (bounds x).1.ne').toContinuousLinearEquiv
  have hL : HasFDerivAt e (L : EndE n) x := by
    rw [he]
    exact shiftDeriv hv h x
  exact e.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ y) hL (hd.contDiffAt)

private lemma jacCont (hv : ContDiff ℝ ∞ v) (h : ℝ) : Continuous (jac v h) :=
  (continuous_iff_continuousAt.mpr (fun A : EndE d => (analyticD A).continuousAt)).comp
    ((hv.continuous_fderiv (by simp)).const_smul h)

private lemma densities (hv : ContDiff ℝ ∞ v) {h : ℝ} (hp : ∀ x, 0 < jac v h x)
    (e : E d ≃ₜ E d) (he : ⇑e = shift v h) (hd : ContDiff ℝ ∞ (⇑e : E d → E d))
    (μ : ProbabilityMeasure (E d)) (ha : (μ : Measure (E d)) ≪ euclideanVolume d) :
    let ν := μ.map (shift v h)
    (ν : Measure (E d)) ≪ euclideanVolume d ∧
    ∀ᵐ x ∂euclideanVolume d, entropyDensity ν (euclideanVolume d) (shift v h x) =
      entropyDensity μ (euclideanVolume d) x / jac v h x := by
  rw [← he]
  let m := euclideanVolume d
  let J := fun x => ENNReal.ofReal (jac v h x)
  have hj : Measurable J := (jacCont hv h).measurable.ennreal_ofReal
  have area (s : Set (E d)) (hs : MeasurableSet s) (w : E d → ℝ≥0∞) (hw : Measurable w) :
      (∫⁻ y in e '' s, w y ∂m) = ∫⁻ x in s, w (e x) * J x ∂m := by
    have hd1 : ContDiff ℝ 1 (⇑e : E d → E d) := hd.of_le (by simp)
    have a := (OTEuclideanArea.changeOfVariables isOpen_univ
      hd1.locallyLipschitz.locallyLipschitzOn
      (subset_univ s) hs e.injective.injOn).2 hw
    refine a.trans (lintegral_congr fun x => ?_)
    rw [he, (shiftDeriv hv h x).fderiv]
    change _ * ENNReal.ofReal |jac v h x| = _
    rw [abs_of_pos (hp x)]
  have push : (m.withDensity J).map e = m := by
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs,
      withDensity_apply _ (e.continuous.measurable hs)]
    have a := area _ (e.continuous.measurable hs) (fun _ => 1) measurable_const
    rw [image_preimage_eq _ e.surjective] at a
    simpa using a.symm
  have hab : m ≪ m.withDensity J := withDensity_absolutelyContinuous' hj.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  let ν := μ.map e
  have hn : (ν : Measure (E d)) ≪ m := by
    have a := (ha.trans hab).map e.continuous.measurable
    rw [push] at a
    exact a
  refine ⟨hn, ?_⟩
  let u := entropyDensity ν m
  obtain ⟨hu,hu0,hν⟩ := OTEntropy.densityLaw ν m hn
  obtain ⟨hr,hr0,hμ⟩ := OTEntropy.densityLaw μ m ha
  have eq : m.withDensity (fun x => ENNReal.ofReal (u (e x)) * J x) =
      (μ : Measure (E d)) := by
    ext s hs
    rw [withDensity_apply _ hs, ← area s hs (fun x => ENNReal.ofReal (u x)) hu.ennreal_ofReal,
      ← withDensity_apply _ (e.measurableEmbedding.measurableSet_image' hs), hν]
    change (μ : Measure (E d)).map e (e '' s) = _
    rw [Measure.map_apply e.continuous.measurable (e.measurableEmbedding.measurableSet_image' hs),
      preimage_image_eq _ e.injective]
  filter_upwards [density_unique ((hu.comp e.continuous.measurable).ennreal_ofReal.mul hj).aemeasurable
    hr.ennreal_ofReal.aemeasurable (eq.trans hμ.symm)] with x hx
  apply (eq_div_iff (hp x).ne').mpr
  have hreal := congrArg ENNReal.toReal hx
  simpa only [Pi.mul_apply, Function.comp_apply, J, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hu0 _),
    ENNReal.toReal_ofReal (hp x).le, ENNReal.toReal_ofReal (hr0 _)] using hreal

private lemma logInt (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) {h : ℝ}
    (hp : ∀ x, 0 < jac v h x) (μ : ProbabilityMeasure (E d)) :
    Integrable (fun x => log (jac v h x)) (μ : Measure (E d)) := by
  apply ((jacCont hv h).log (fun x => (hp x).ne')).integrable_of_hasCompactSupport
  exact (hc.fderiv ℝ).comp_left (g := fun A => log (D (h • A))) (by rw [show h • (0 : EndE d) = 0 by ext; simp, D_zero, log_one])

private abbrev rho (μ : ProbabilityMeasure (E d)) := entropyDensity μ (euclideanVolume d)

private lemma logFormula (μ : ProbabilityMeasure (E d))
    (ha : (μ : Measure (E d)) ≪ euclideanVolume d) :
    entropy μ = integral (μ : Measure (E d)) (fun x => ↑(log (rho μ x))) := by
  obtain ⟨hr,hr0,hμ⟩ := OTEntropy.densityLaw μ _ ha
  unfold entropy entropyAgainst
  rw [ite_eq_left ha, density_integral hr.ennreal_ofReal.aemeasurable hμ]
  unfold integral
  simp only [rho, ← EReal.coe_neg, EReal.real_coe_toENNReal, ← mul_neg,
    ENNReal.ofReal_mul (hr0 _)]

private lemma logAdmissible (μ : ProbabilityMeasure (E d)) (hm : HasFiniteMoment 2 μ)
    (ha : (μ : Measure (E d)) ≪ euclideanVolume d) :
    Admissible (μ : Measure (E d)) (fun x => ↑(log (rho μ x))) := by
  obtain ⟨hr,hr0,hμ⟩ := OTEntropy.densityLaw μ _ ha
  refine ⟨hr.log.coe_real_ereal, fun _ => EReal.coe_ne_bot _, ?_⟩
  rw [density_lintegral hr.ennreal_ofReal.aemeasurable hμ]
  simpa only [rho, ← EReal.coe_neg, EReal.real_coe_toENNReal, ← mul_neg,
    ENNReal.ofReal_mul (hr0 _)] using (entropy_admissible μ hm ha).2.2

theorem transport : transportSpec := by
  intro n v hv hc
  obtain ⟨_,_,hg⟩ := geometry v hv hc
  filter_upwards [hg] with h hh
  intro μ hm hf
  have ha : (μ : Measure (E n)) ≪ euclideanVolume n := by
    by_contra hna
    exact hf (by unfold entropy entropyAgainst; rw [ite_eq_right hna])
  obtain ⟨⟨e,he,hd,_⟩,hb⟩ := hh
  have hp := fun x => (hb x).1
  obtain ⟨hn,hq⟩ := densities hv hp e he hd μ ha
  refine ⟨hn,hq,?_⟩
  let ν := μ.map (shift v h)
  have hi : Integrable (fun x => -log (jac v h x)) (μ : Measure (E n)) := (logInt hv hc hp μ).neg
  have hmj := (jacCont hv h).measurable.log.neg
  have had : Admissible (μ : Measure (E n)) (fun x => ↑(-log (jac v h x))) :=
    ⟨hmj.coe_real_ereal, fun _ => EReal.coe_ne_bot _, hi.neg.lintegral_lt_top⟩
  have hs : Measurable (shift v h) := he ▸ e.continuous.measurable
  have hu : Measurable (fun x => (↑(log (rho ν x)) : EReal)) :=
    (OTEntropy.densityLaw ν _ hn).1.log.coe_real_ereal
  rw [logFormula _ hn, logFormula _ ha, ProbabilityMeasure.toMeasure_map,
    A056.OT.integral_map hs.aemeasurable hu.aemeasurable]
  have hadd := (integral_add (logAdmissible μ hm ha) had).2
  rw [integral_real hi, integral_neg] at hadd
  refine Eq.trans (A056.OT.integral_congr_ae ?_) hadd
  obtain ⟨hr,_,hrμ⟩ := OTEntropy.densityLaw μ _ ha
  filter_upwards [ha.ae_le hq, (density_bounds hr.ennreal_ofReal.aemeasurable hrμ).2] with x hx hx'
  have hpos := ENNReal.ofReal_pos.mp hx'.1
  change (↑(log (entropyDensity ν (euclideanVolume n) (shift v h x))) : EReal) = _
  rw [hx, log_div hpos.ne' (hp x).ne', sub_eq_add_neg, EReal.coe_add]

private lemma divInt (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (μ : ProbabilityMeasure (E d)) : Integrable (divField v) (μ : Measure (E d)) := by
  let L : EndE d →ₗ[ℝ] ℝ :=
    { toFun := T
      map_add' := by intros; simp [T]
      map_smul' := by intros; simp [T] }
  exact (L.toContinuousLinearMap.continuous.comp (hv.continuous_fderiv (by simp))).integrable_of_hasCompactSupport
    ((hc.fderiv ℝ).comp_left (g := L) (map_zero L))

open Asymptotics in
theorem variation : variationSpec := by
  intro n v hv hc μ hm hf
  obtain ⟨C,_,hg⟩ := geometry v hv hc
  have hbot : entropy μ ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (entropy_lowerBound μ hm zero_lt_one)
  have hzero : μ.map (shift v 0) = μ := by
    have eq : shift v 0 = id := by ext; simp [shift]
    rw [eq]
    apply Subtype.ext
    exact Measure.map_id
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (show 1 < 2 by decide))
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hg, transport v hv hc] with h hh ht
  have hj := logInt hv hc (fun x => (hh.2 x).1) μ
  have b : ‖∫ x, log (jac v h x) - h * divField v x ∂(μ : Measure (E n))‖ ≤ C * h^2 := by
    have a : ∀ᵐ x ∂(μ : Measure (E n)), ‖log (jac v h x) - h * divField v x‖ ≤ C * h^2 :=
      Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hh.2 x).2
    simpa using norm_integral_le_of_norm_le_const a
  rw [integral_sub hj ((divInt hv hc μ).const_mul h), integral_const_mul] at b
  rw [zero_add, hzero, (ht μ hm hf).2.2,
    EReal.toReal_add hf hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe, smul_eq_mul, Real.norm_eq_abs (h^2), abs_of_nonneg (sq_nonneg h)]
  convert b using 1
  rw [← norm_neg]
  congr 1
  ring

/-- The perturbed law stays in the domain of Lebesgue entropy, even for large steps. -/
theorem shiftMoment (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    (μ : ProbabilityMeasure (E d)) (hm : HasFiniteMoment 2 μ) (h : ℝ) :
    HasFiniteMoment 2 (μ.map (shift v h)) := by
  obtain ⟨o, ho⟩ := hm
  have hs : Continuous (shift v h) := continuous_id.add (hv.continuous.const_smul h)
  let g := fun x => dist o x ^ (2 : ℝ)
  have hg : Continuous g := (continuous_const.dist continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
  refine ⟨o, (integrable_map_measure hg.aestronglyMeasurable hs.aemeasurable).mpr ?_⟩
  have hsub : HasCompactSupport (g ∘ shift v h - g) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    apply subset_tsupport v
    intro hx0
    exact hx (by simp [shift, hx0])
  have hi : Integrable (g ∘ shift v h - g) (μ : Measure (E d)) :=
    ((hg.comp hs).sub hg).integrable_of_hasCompactSupport hsub
  simpa only [sub_add_cancel] using hi.add (show Integrable g _ from ho)

end A056.OT.Perturbation
