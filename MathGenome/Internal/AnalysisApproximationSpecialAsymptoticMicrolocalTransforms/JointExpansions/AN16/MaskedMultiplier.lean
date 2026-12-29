import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MaskedMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory JointExpansions.AN19 Filter Metric Set Complex
open private joint regular decay from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.Backprojection
namespace JointExpansions.AN16.MaskedMultiplier
variable {n : ℕ}
open JointExpansions.AN16.Backprojection
local notation "cπ" => (2 * (Real.pi : ℂ))

private def flipDir (v : Direction n) : Direction n := ⟨-v.val, by simp⟩
private def wt (a : Direction n → ℂ) (v : Direction n) : ℂ := ↑(‖a v‖ ^ 2)
private def coeff (a : Direction n → ℂ) (v : Direction n) :=
  cπ ^ (n-1) * (wt a v + wt a (flipDir v))

private lemma coeffCont {a : Direction n → ℂ} (ha : Continuous a) :
    Continuous (coeff a) := by
  unfold coeff wt flipDir
  fun_prop

private lemma symEq (a : Direction n → ℂ) (x : E n) (hx : x ≠ 0) :
    symbol a x = coeff a (homeomorphUnitSphereProd (E n) ⟨x,hx⟩).1 *
      (↑((‖x‖ ^ (n-1))⁻¹) : ℂ) := by
  simp only [symbol, dite_eq_left hx, coeff, flipDir, wt]
  ring

private lemma symMeas {a : Direction n → ℂ} (ha : Continuous a) :
    Measurable (symbol a) := by
  apply measurable_of_measurable_on_compl_singleton 0
  have he : (fun x : ({0}ᶜ : Set (E n)) => symbol a x.val) =
      fun x => coeff a (homeomorphUnitSphereProd (E n) x).1 *
      (↑((‖x.val‖ ^ (n-1))⁻¹) : ℂ) := funext fun x => symEq a _ x.property
  have hc := coeffCont ha
  change Measurable (fun x : ({0}ᶜ : Set (E n)) => symbol a x.val)
  rw [he]
  fun_prop

private lemma symBound {a : Direction n → ℂ} (ha : Continuous a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖symbol a x‖ ≤ C * (‖x‖ ^ (n-1))⁻¹ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (coeffCont ha).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x = 0
  · simp only [hx, symbol, ne_eq, not_true_eq_false, dite_false, norm_zero]
    positivity
  rw [symEq a x hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((hC _ (mem_univ _)).trans (le_max_left _ _)) (by positivity)

private lemma localSym [NeZero n] {a : Direction n → ℂ} (ha : Continuous a) (r : ℝ) :
    IntegrableOn (symbol a) (ball 0 r) := by
  obtain ⟨C,hpos,hC⟩ := symBound ha
  have hi : IntegrableOn (fun x : E n => (‖x‖ ^ (n-1))⁻¹) (ball 0 r) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun y => (y ^ (n-1))⁻¹)]
    refine (integrableOn_const (μ := volume) (C := (1 : ℝ)) (by simp)).congr_fun ?_ measurableSet_Ioo
    intro y hy
    simp [E, smul_eq_mul, ne_of_gt hy.1]
  exact (hi.const_mul C).mono' (symMeas ha).aestronglyMeasurable (Eventually.of_forall hC)

private lemma globalSym [NeZero n] {a : Direction n → ℂ} (ha : Continuous a)
    (f : SchwartzMap (E n) ℂ) :
    Integrable (fun ξ => symbol a ξ * fourier f ξ) := by
  obtain ⟨C,hpos,hC⟩ := symBound ha
  obtain ⟨g,hg⟩ := (FourierScale.schwartz f).1
  rw [← hg]
  have hm := ((symMeas ha).mul g.continuous.measurable)
  rw [← integrableOn_univ, ← union_compl_self (ball (0 : E n) 1), integrableOn_union]
  constructor
  · obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : E n) 1).exists_bound_of_continuousOn
      g.continuous.continuousOn
    refine ((localSym ha 1).norm.mul_const D).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hD x (ball_subset_closedBall hx)) (norm_nonneg _)
  · refine ((show Integrable g from g.integrable).norm.const_mul C).integrableOn.mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hx' : 1 ≤ ‖x‖ := by simpa using hx
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (mul_le_of_le_one_right
      (hpos)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hx')))) (norm_nonneg _)

private lemma polar [NeZero n] (a : Direction n → ℂ) (G : E n → ℂ)
    (hi : Integrable (fun x => symbol a x * G x)) :
    (∫ x, symbol a x * G x) =
      ∫ v : Direction n, coeff a v * (∫ r in Ioi (0 : ℝ), G (r • v.val)) ∂surfaceMeasure n := by
  let e := homeomorphUnitSphereProd (E n)
  let F := fun x => symbol a x * G x
  let H := fun p : Direction n × Ioi (0 : ℝ) => F (e.symm p).val
  have hp := MeasurePreserving.symm e.toMeasurableEquiv (PolarVolume.polar n)
  have hj := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : E n)).compl).mp
    (show IntegrableOn F {0}ᶜ from hi.integrableOn)
  have hh : Integrable H ((surfaceMeasure n).prod (Measure.volumeIoiPow (n-1))) :=
    hp.integrable_comp_of_integrable hj
  have he : (∫ p, H p ∂(surfaceMeasure n).prod (Measure.volumeIoiPow (n-1))) = ∫ x, F x := by
    refine (hp.integral_comp e.toMeasurableEquiv.symm.measurableEmbedding
      (F ∘ Subtype.val)).trans ?_
    unfold euclideanVolume
    simp only [Function.comp_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  have := (PolarVolume.sphere n).1
  change (∫ x, F x) = _
  rw [← he, integral_prod _ hh]
  apply integral_congr_ae
  filter_upwards with v
  rw [← integral_const_mul, ← integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => coeff a v * G (r • v.val))]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with r
  have hr : 0 < r.val := r.property
  have hnorm : ‖(e.symm (v,r)).val‖ = r.val := by
    simp [e, norm_smul, abs_of_pos hr]
  have hd : homeomorphUnitSphereProd (E n) (e.symm (v,r)) = (v,r) := e.apply_symm_apply _
  simp only [H, F, symEq a _ (e.symm (v,r)).property, hd, hnorm, NNReal.smul_def,
    Real.coe_toNNReal _ (pow_nonneg hr.le _), Complex.real_smul, Complex.ofReal_inv]
  rw [show (e.symm (v,r)).val = r.val • v.val from homeomorphUnitSphereProd_symm_apply_coe _ _]
  have hne : (↑(r.val ^ (n-1)) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr (n-1)).ne'
  field_simp

private lemma lineInt {g : ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hb : ∀ s : ℝ, (1 + ‖s‖)^2 * ‖g s‖ ≤ C) : Integrable g := by
  have hi := (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := (2 : ℕ))
    (by simp)).const_mul C
  refine hi.mono' hg.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖s‖), Real.rpow_natCast, ← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hb s

private lemma rapid (f : SchwartzMap (E n) ℂ) :
    ∃ C : ℝ, ∀ x, (1 + ‖x‖)^2 * ‖fourier f x‖ ≤ C := by
  obtain ⟨g,hg⟩ := (FourierScale.schwartz f).1
  rw [← hg]
  have h := fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (2,0)) (le_refl 2) (le_refl 0) g x
  simp only [norm_iteratedFDeriv_zero] at h
  exact ⟨_, h⟩

private lemma invert (hn : 2 ≤ n) (f : SchwartzMap (E n) ℂ) (v : Direction n) (t : ℝ) :
    R f v t = cπ⁻¹ * ∫ s : ℝ, exp (I * ↑(s*t)) * fourier f (s • v.val) := by
  let e : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  let g := R f v
  let G := fun s : ℝ => fourier f (s • v.val)
  have hs := (C05_01.uniformData hn f).1
  have hc : Continuous g := (joint (regular hs)).comp (f := fun s => (v,s)) (by fun_prop)
  obtain ⟨D,hD⟩ := decay hs 2
  have hi := lineInt hc (hD v)
  have hF : Continuous (fourier f) := (FourierScale.l1 f f.integrable).1
  obtain ⟨C,hC⟩ := rapid f
  have hG : Integrable G := by
    refine lineInt (C := C) (by unfold G; fun_prop) (fun s => ?_)
    simpa [G,norm_smul] using hC (s • v.val)
  have eq : fourier (g ∘ e) = G ∘ e := by
    funext x
    exact (FourierScale.realCoordinates g x).1.trans (C05_02.slice hn f v (x 0))
  have ht := (FourierScale.l1 (g ∘ e) (he.integrable_comp_of_integrable hi)).2.2.2
  rw [eq] at ht
  have hcont : Continuous (g ∘ e) := hc.comp (show Continuous (fun x : E 1 => x 0) by fun_prop)
  have h := (ht (he.integrable_comp_of_integrable hG)).2 (e.symm t) (hcont.continuousAt)
  have heq : (e.symm t) 0 = t := e.apply_symm_apply _
  refine Eq.trans ?_ ((h.trans (FourierScale.realCoordinates G (e.symm t)).2).trans ?_)
  · simp [g]
  · rw [heq]

private def halfRay (G : E n → ℂ) (v : Direction n) :=
  ∫ r in Ioi (0 : ℝ), G (r • v.val)

private lemma halfCont {G : E n → ℂ} (hG : Continuous G) {C : ℝ}
    (hb : ∀ x, (1 + ‖x‖)^2 * ‖G x‖ ≤ C) : Continuous (halfRay G) := by
  have hi := (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := (2 : ℕ))
    (by simp)).const_mul C
  refine continuous_of_dominated (F := fun (v : Direction n) (r : ℝ) => G (r • v.val))
    (fun v => Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (hi.integrableOn (s := Ioi 0)) (Eventually.of_forall fun r => by fun_prop)
  intro v
  filter_upwards with r
  simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖r‖), Real.rpow_natCast, ← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa [norm_smul] using hb (r • v.val)

private lemma signed [NeZero n] {a : Direction n → ℂ} (ha : Continuous a)
    {G : E n → ℂ} (hG : Continuous G) {C : ℝ}
    (hb : ∀ x, (1 + ‖x‖)^2 * ‖G x‖ ≤ C) :
    (∫ v : Direction n, wt a v * (∫ r : ℝ, G (r • v.val)) ∂surfaceMeasure n) =
    ∫ v : Direction n, (wt a v + wt a (flipDir v)) * halfRay G v ∂surfaceMeasure n := by
  have := (PolarVolume.sphere n).1
  have hf : Continuous (@flipDir n) := by unfold flipDir; fun_prop
  have hw : Continuous (wt a) := by unfold wt; fun_prop
  have hh := halfCont hG hb
  have hint {g : Direction n → ℂ} (hc : Continuous g) : Integrable g (surfaceMeasure n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (v : Direction n) :
      (∫ r : ℝ, G (r • v.val)) = halfRay G v + halfRay G (flipDir v) := by
    have hi : Integrable (fun r : ℝ => G (r • v.val)) :=
      lineInt (C := C) (by fun_prop) fun r => by simpa [norm_smul] using hb (r • v.val)
    rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi]
    unfold halfRay flipDir
    congr 1
    simpa only [neg_zero, neg_smul, smul_neg] using
      (integral_comp_neg_Ioi 0 (fun r : ℝ => G (r • v.val))).symm
  simp_rw [he, mul_add, add_mul]
  rw [integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      integral_add (hint (by fun_prop)) (hint (by fun_prop))]
  congr 1
  have hp : MeasurePreserving flipDir (surfaceMeasure n) (surfaceMeasure n) :=
    PolarVolume.invariant n (LinearIsometryEquiv.neg ℝ)
  let H := fun v : Direction n => wt a (flipDir v) * halfRay G v
  have hc : Continuous H := by unfold H; fun_prop
  have hm : AEStronglyMeasurable H (Measure.map flipDir (surfaceMeasure n)) :=
    hc.aestronglyMeasurable
  have h := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with v
  simp [H,flipDir]

theorem pointwiseIdentity {n : ℕ} (hn : 2 ≤ n) {a : Direction n → ℂ} (ha : Continuous a)
    (f : SchwartzMap (E n) ℂ) :
    normal a f = inverseFourier (fun ξ => symbol a ξ * fourier f ξ) := by
  haveI : NeZero n := ⟨by omega⟩
  funext x
  let G := fun ξ : E n => exp (I * ↑(dot x ξ)) * fourier f ξ
  have hc : Continuous (fourier f) := (FourierScale.l1 f f.integrable).1
  have hg : Continuous G := by unfold G dot; fun_prop
  have hnorm (ξ) : ‖G ξ‖ = ‖fourier f ξ‖ := by simp [G,Complex.norm_exp]
  obtain ⟨C,hC⟩ := rapid f
  have hb : ∀ ξ, (1 + ‖ξ‖)^2 * ‖G ξ‖ ≤ C := fun ξ => by rw [hnorm]; exact hC ξ
  have hi : Integrable (fun ξ => symbol a ξ * G ξ) := by
    refine (globalSym ha f).norm.mono' ((symMeas ha).mul hg.measurable).aestronglyMeasurable ?_
    filter_upwards with ξ
    simp only [Pi.mul_apply, norm_mul, hnorm, le_refl]
  have he (v : Direction n) : R f v (dot x v.val) =
      cπ⁻¹ * (∫ r : ℝ, G (r • v.val)) := by
    rw [invert hn f v]
    simp only [G, dot, real_inner_smul_right]
  have hleft : normal a f x =
      cπ⁻¹ * (∫ v : Direction n, wt a v * (∫ r : ℝ, G (r • v.val)) ∂surfaceMeasure n) := by
    unfold normal backprojection
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [he]
    unfold wt
    ring
  rw [hleft, signed ha hg hb, inverseFourier, euclideanVolume]
  have hright (ξ : E n) :
      exp (I * ↑(dot x ξ)) * (symbol a ξ * fourier f ξ) = symbol a ξ * G ξ := by
    unfold G
    ring
  simp_rw [hright]
  rw [polar a G hi]
  unfold coeff halfRay
  simp_rw [mul_assoc (cπ ^ (n-1)), integral_const_mul]
  have hn' : n = n-1+1 := by omega
  have hp : cπ ^ n = cπ ^ (n-1) * cπ := by
    conv => lhs; rw [hn', pow_succ]
  rw [hp]
  have hz : cπ ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  field_simp

theorem identity : Expected.identity := by
  intro n hn a ha
  haveI : NeZero n := ⟨by omega⟩
  constructor
  · intro x
    exact ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), localSym ha _⟩
  intro f
  have hi := globalSym ha f
  refine ⟨hi, ?_⟩
  let u := P102.Specs.U3.TemperedFourier.regularLp_value (memLp_one_iff_integrable.mpr hi).toLp
  refine ⟨inverseFourierDual u, ?_, ?_⟩
  · rw [pointwiseIdentity hn ha f]
    exact (TemperedTransform.l1 _ hi).2.2
  · rw [((TemperedTransform.dual n).2.2 u).2]
    exact (TemperedTransform.l1 _ hi).1

end JointExpansions.AN16.MaskedMultiplier
