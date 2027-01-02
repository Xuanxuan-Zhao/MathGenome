import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaussianEntropy
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Real Filter Topology
open scoped ContDiff
namespace IndexGeometry.GEO12.Gaussian
variable {n : ℕ} {τ : ℝ}

lemma integral_gamma (g : Space n → ℝ) :
    (∫ x, g x ∂gamma n τ) = ∫ x, density τ x * g x := by
  have hc : Continuous (density (n := n) τ) := by unfold density; fun_prop
  rw [gamma, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp [density, ENNReal.toReal_ofReal (exp_pos _).le]

lemma probability (n : ℕ) (ht : 0 < τ) : IsProbabilityMeasure (gamma n τ) := by
  have e := integral_gamma (n := n) (τ := τ) (fun _ => 1)
  rw [integral_const, smul_eq_mul, mul_one] at e
  rw [isProbabilityMeasure_iff_real, e]
  simp only [density, mul_one, exp_sub]
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    show π / (1 / (4 * τ)) = 4 * π * τ by field_simp,
    Real.rpow_def_of_pos (by positivity)]
  simp [Space, logFactor, mul_comm, (exp_pos _).ne']

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private def mix (f : E → ℝ) (a : ℝ) (x : E) :=
  (1-a) * f x ^ 2 + a

private lemma derivativeBound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ b : ℝ, ∀ x, ‖fderiv ℝ g x‖ ≤ b :=
  (hs.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))

private lemma bounds {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hs' : HasCompactSupport g) :
    ∃ b c d : ℝ, (∀ x, ‖g x‖ ≤ b) ∧ (∀ x, ‖fderiv ℝ g x‖ ≤ c) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ d := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  obtain ⟨b,hb⟩ := hs'.exists_bound_of_continuous hg.continuous
  obtain ⟨c,hc⟩ := derivativeBound hg hs'
  obtain ⟨d,hd'⟩ := derivativeBound hd (hs'.fderiv ℝ)
  exact ⟨b,c,d,hb,hc,hd'⟩

private lemma mix_bound {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ l b : ℝ, 0 < l ∧ ∀ x, l ≤ mix f a x ∧ mix f a x ≤ b ∧
      ‖fderiv ℝ (mix f a) x‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ (mix f a)) x‖ ≤ b := by
  let g := fun x => (1-a) * f x ^ 2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hs' : HasCompactSupport g := by
    simp only [g, sq]
    exact HasCompactSupport.mul_left (f := fun _ => 1-a) (hs.mul_right (f' := f))
  obtain ⟨b,c,d,hb,hc,hd'⟩ := bounds hg hs'
  have he : fderiv ℝ (mix f a) = fderiv ℝ g := by
    funext x
    exact ((hg.differentiable (by simp) x).hasFDerivAt.add_const a).fderiv
  rw [he]
  refine ⟨a, max (b+a) (max c d), ha.1, fun x => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ha.2.le) (sq_nonneg _))
  · apply le_max_of_le_left
    change g x + a ≤ b + a
    gcongr
    exact (le_abs_self _).trans (hb x)
  · exact le_max_of_le_right (le_max_of_le_left (hc x))
  · exact le_max_of_le_right (le_max_of_le_right (hd' x))

private lemma mix_info {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (x : E) :
    ‖fderiv ℝ (mix f a) x‖ ^ 2 / mix f a x ≤ 4 * ‖fderiv ℝ f x‖ ^ 2 := by
  have e := ((((hf.differentiable (by simp) x).hasFDerivAt.pow 2).const_mul (1-a)).add_const a).fderiv
  unfold mix
  rw [e, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.norm_eq_abs, sq_abs]
  have ha' := ha.1
  have hb := sub_pos.mpr ha.2
  apply (div_le_iff₀ (by positivity)).mpr
  simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  have h : (1-a)^2 * (f x)^2 ≤ (1-a) * (f x)^2 + a := by
    nlinarith [mul_nonneg (mul_nonneg ha'.le hb.le) (sq_nonneg (f x))]
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ 4 * ‖fderiv ℝ f x‖ ^ 2 by positivity) using 1
  ring

variable [MeasurableSpace E] [BorelSpace E]
private lemma mix_limit {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun a => ∫ x, mix f a x * log (mix f a x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, f x ^ 2 * log (f x ^ 2) ∂μ)) := by
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := b^2+1)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards with a
    exact (continuous_mul_log.comp (show Continuous (mix f a) by
      unfold mix; have := hf.continuous; fun_prop)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    refine ae_of_all _ fun x => hC (mix f a x) ?_
    have hx := hb x
    rw [Real.norm_eq_abs] at hx
    have h := sq_le_sq.mpr (hx.trans (le_abs_self _))
    unfold mix
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) (sq_nonneg _)) ha.1.le
    · nlinarith [ha.2, mul_nonneg ha.1.le (sq_nonneg (f x))]
  · refine ae_of_all _ fun x => continuous_mul_log.continuousAt.tendsto.comp ?_
    have c : Continuous (fun a => mix f a x) := by unfold mix; fun_prop
    simpa [mix] using (c.tendsto 0).mono_left nhdsWithin_le_nhds
end

/-- Apply the positive-density inequality to (1-a)f²+a and pass to the limit. -/
lemma square_logSobolev (H : Specs.IndexGeometry.GEO12.Gaussian.logSobolev)
    (ht : 0 < τ) {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (hn : (∫ x, f x ^ 2 ∂gamma n τ) = 1) :
    (∫ x, f x ^ 2 * log (f x ^ 2) ∂gamma n τ) ≤
      τ * ∫ x, 4 * ‖fderiv ℝ f x‖ ^ 2 ∂gamma n τ := by
  let := probability n ht
  apply le_of_tendsto (mix_limit hf hs (gamma n τ))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
  have hm : ContDiff ℝ ∞ (mix f a) := by unfold mix; fun_prop
  have hn' : (∫ x, mix f a x ∂gamma n τ) = 1 := by
    have hi := Integrable.of_integral_ne_zero (μ := gamma n τ)
      (f := fun x => f x ^ 2) (by rw [hn]; norm_num)
    unfold mix
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, hn,
      integral_const]
    simp
  apply (H n τ ht _ hm (mix_bound hf hs ha) hn').trans
  apply mul_le_mul_of_nonneg_left _ ht.le
  refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) ?_ (ae_of_all _ (mix_info hf ha))
  · exact div_nonneg (sq_nonneg _) ((mix_bound hf hs ha).choose_spec.choose_spec.1.le.trans
      ((mix_bound hf hs ha).choose_spec.choose_spec.2 x).1)
  · have hd := hf.continuous_fderiv (by simp)
    obtain ⟨b,hb⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hd
    apply Integrable.const_mul
    refine Integrable.of_bound (hd.norm.pow 2).aestronglyMeasurable (b^2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x) _

open scoped RealInnerProductSpace

lemma radial_parts {g : Space n → ℝ} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    (∫ x, fderiv ℝ g x x) = -(n : ℝ) * ∫ x, g x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let L := fun i => innerSL ℝ (b i)
  have hd := hg.continuous_fderiv (by simp)
  have hi (i : Fin n) : Integrable (fun x => L i x * fderiv ℝ g x (b i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (L i).continuous.mul (hd.clm_apply continuous_const)
    · exact HasCompactSupport.mul_left (f := L i) ((hs.fderiv ℝ).comp_left
        (g := fun T : Space n →L[ℝ] ℝ => T (b i)) rfl)
  have he (i : Fin n) : (∫ x, L i x * fderiv ℝ g x (b i)) = -(∫ x, g x) := by
    have e (x : Space n) : fderiv ℝ (L i) x (b i) = 1 := by
      rw [(L i).hasFDerivAt.fderiv]
      change ⟪b i, b i⟫ = 1
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have h1 : Integrable (fun x => fderiv ℝ (L i) x (b i) * g x) := by
      simp only [e, one_mul]
      exact hg.continuous.integrable_of_hasCompactSupport hs
    have h2 : Integrable (fun x => L i x * g x) :=
      ((L i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left (f := L i) hs)
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 (hi i) h2
      (fun x _ => (L i).differentiableAt) (fun x _ => hg.differentiable (by simp) x)]
    simp only [e, one_mul]
  have eq (x : Space n) : fderiv ℝ g x x = ∑ i, L i x * fderiv ℝ g x (b i) := by
    simpa [map_sum, L] using (congrArg (fderiv ℝ g x) (b.sum_repr' x)).symm
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [he]

open InnerProductSpace
private lemma dual_norm_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] ℝ) (x : E) (a : ℝ) :
    ‖L + a • innerSL ℝ x‖ ^ 2 = ‖L‖ ^ 2 + 2 * (a * L x) + a ^ 2 * ‖x‖ ^ 2 := by
  let y := (toDual ℝ E).symm L
  have e : L + a • innerSL ℝ x = toDual ℝ E (y + a • x) := by
    ext z
    simp [toDual_apply_apply, y]
  have en : ‖y‖ = ‖L‖ := (toDual ℝ E).symm.norm_map _
  have ey : ⟪y,x⟫ = L x := toDual_symm_apply
  rw [e, LinearIsometryEquiv.norm_map, norm_add_sq_real, en, real_inner_smul_right, ey,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Exponent of the reciprocal square root of the Gaussian density. -/
private def tilt (τ : ℝ) (x : Space n) := (1 / (8 * τ)) * ‖x‖ ^ 2 + logFactor n τ / 2

private lemma tilt_cancel (x : Space n) :
    density τ x * exp (tilt τ x) ^ 2 = 1 := by
  rw [sq, ← exp_add, density, ← exp_add]
  unfold tilt
  convert exp_zero using 2
  ring

private lemma tilt_energy {w : Space n → ℝ} (hw : ContDiff ℝ ∞ w) (x : Space n) :
    density τ x * ‖fderiv ℝ (fun y => exp (tilt τ y) * w y) x‖ ^ 2 =
      ‖fderiv ℝ w x‖ ^ 2 + 2 * ((w x / (4 * τ)) * fderiv ℝ w x x) +
        (w x / (4 * τ)) ^ 2 * ‖x‖ ^ 2 := by
  have hd := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / (8 * τ))).add_const
    (logFactor n τ / 2)).exp
  have eq : fderiv ℝ (fun y => exp (tilt τ y) * w y) x =
      exp (tilt τ x) • (fderiv ℝ w x + (w x / (4 * τ)) • innerSL ℝ x) := by
    refine (hd.mul (hw.differentiable (by simp) x).hasFDerivAt).fderiv.trans ?_
    ext z
    simp [tilt, two_smul]
    ring
  rw [eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, tilt_cancel, one_mul,
    dual_norm_sq]

private lemma tilt_mass (x : Space n) (u : ℝ) :
    density τ x * (exp (tilt τ x) * u)^2 = u^2 := by
  rw [mul_pow, ← mul_assoc, tilt_cancel, one_mul]

private lemma tilt_entropy (x : Space n) (u : ℝ) :
    density τ x * ((exp (tilt τ x) * u)^2 * log ((exp (tilt τ x) * u)^2)) =
      u^2 * (2 * tilt τ x + log (u^2)) := by
  rw [← mul_assoc, tilt_mass]
  by_cases hu : u = 0
  · simp [hu]
  rw [mul_pow, log_mul (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]

private lemma tilt_difference (ht : 0 < τ) {w : Space n → ℝ} (hw : ContDiff ℝ ∞ w)
    (x : Space n) :
    let f := fun y => exp (tilt τ y) * w y
    τ * (density τ x * (4 * ‖fderiv ℝ f x‖ ^ 2)) -
      density τ x * (f x ^ 2 * log (f x ^ 2)) =
    (4 * τ * ‖fderiv ℝ w x‖ ^ 2 - w x ^ 2 * log (w x ^ 2)) +
      fderiv ℝ (fun y => w y ^ 2) x x - logFactor n τ * w x ^ 2 := by
  dsimp only
  rw [mul_left_comm (density τ x) 4, tilt_energy hw, tilt_entropy,
    ((hw.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv]
  simp only [tilt, smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  ring

private lemma entropy_int {w : Space n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) :
    Integrable (fun x => w x ^ 2 * log (w x ^ 2)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact continuous_mul_log.comp (hw.continuous.pow 2)
  exact hs.comp_left (g := fun u : ℝ => u^2 * log (u^2)) (by simp)

private lemma energy_int {w : Space n → ℝ} (hw : ContDiff ℝ ∞ w)
    (hs : HasCompactSupport w) :
    Integrable (fun x => ‖fderiv ℝ w x‖ ^ 2) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hw.continuous_fderiv (by simp)).norm.pow 2
  exact (hs.fderiv ℝ).comp_left (g := fun T : Space n →L[ℝ] ℝ => ‖T‖^2) (by simp)

set_option maxHeartbeats 450000 in
theorem euclideanW_of_logSobolev (H : Specs.IndexGeometry.GEO12.Gaussian.logSobolev) :
    Specs.IndexGeometry.GEO12.Gaussian.euclideanW := by
  intro n τ ht w hw hs hn
  let f := fun y => exp (tilt τ y) * w y
  have hf : ContDiff ℝ ∞ f := by
    unfold f tilt
    exact ((contDiff_const.mul (contDiff_norm_sq ℝ)).add contDiff_const).exp.mul hw
  have hfs : HasCompactSupport f := HasCompactSupport.mul_left (f := fun y => exp (tilt τ y)) hs
  have hfn : (∫ x, f x ^ 2 ∂gamma n τ) = 1 := by
    rw [integral_gamma]
    simp only [f, tilt_mass, hn]
  have h := sub_nonneg.mpr (square_logSobolev H ht hf hfs hfn)
  rw [integral_gamma, integral_gamma, ← integral_const_mul] at h
  have hc : Continuous (density (n := n) τ) := by unfold density; fun_prop
  have hi : Integrable (fun x => density τ x * (f x ^ 2 * log (f x ^ 2))) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hc.mul (continuous_mul_log.comp (hf.continuous.pow 2))
    exact HasCompactSupport.mul_left (f := density τ)
      (hfs.comp_left (g := fun u : ℝ => u^2 * log (u^2)) (by simp))
  have hj : Integrable (fun x => τ * (density τ x * (4 * ‖fderiv ℝ f x‖ ^ 2))) := by
    apply Integrable.const_mul
    apply Continuous.integrable_of_hasCompactSupport
    · exact hc.mul (continuous_const.mul ((hf.continuous_fderiv (by simp)).norm.pow 2))
    · exact HasCompactSupport.mul_left (f := density τ)
        ((hfs.fderiv ℝ).comp_left (g := fun T : Space n →L[ℝ] ℝ => 4 * ‖T‖^2) (by simp))
  have hg : ContDiff ℝ ∞ (fun y => w y ^ 2) := hw.pow 2
  have hgs : HasCompactSupport (fun y => w y ^ 2) :=
    hs.comp_left (g := fun u : ℝ => u^2) (by simp)
  have hk : Integrable (fun x => fderiv ℝ (fun y => w y ^ 2) x x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hg.continuous_fderiv (by simp)).clm_apply continuous_id
    apply (hgs.fderiv ℝ).mono
    intro x hx e
    apply hx
    simp [e]
  have hm : Integrable (fun x => 4 * τ * ‖fderiv ℝ w x‖ ^ 2 - w x ^ 2 * log (w x ^ 2)) := ((energy_int hw hs).const_mul (4 * τ)).sub (entropy_int hw hs)
  have hl := (hg.continuous.integrable_of_hasCompactSupport hgs (μ := volume)).const_mul (logFactor n τ)
  rw [← integral_sub hj hi] at h
  have e := fun x => tilt_difference ht hw x
  dsimp only at e
  unfold f at h
  simp_rw [e] at h
  have hp : Integrable (fun x => 4 * τ * ‖fderiv ℝ w x‖ ^ 2 - w x ^ 2 * log (w x ^ 2) + fderiv ℝ (fun y => w y ^ 2) x x) := hm.add hk
  rw [integral_sub hp hl, integral_add hm hk, radial_parts hg hgs, integral_const_mul,
    hn] at h
  unfold W
  linarith

lemma integrable_gamma {f : Space n → ℝ} :
    Integrable f (gamma n τ) ↔ Integrable (fun x => density τ x * f x) := by
  have hc : Continuous (density (n := n) τ) := by unfold density; fun_prop
  rw [gamma, integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [density, ENNReal.toReal_ofReal (exp_pos _).le]

lemma gamma_first_moment (n : ℕ) (ht : 0 < τ) :
    Integrable (fun x => ‖x‖) (gamma n τ) := by
  let b := 1 / (8 * τ)
  have hb : 0 < b := by unfold b; positivity
  have hi : Integrable (fun x : Space n => exp (-b * ‖x‖^2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    positivity
  rw [integrable_gamma]
  apply (hi.const_mul ((1 + b⁻¹) * exp (-logFactor n τ))).mono'
  · unfold density; fun_prop
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ density τ x from (exp_pos _).le) (norm_nonneg _))]
  have he : ‖x‖ ≤ (1 + b⁻¹) * exp (b * ‖x‖^2) := by
    have h := add_one_le_exp (b * ‖x‖^2)
    have h1 : 1 ≤ exp (b * ‖x‖^2) := Real.one_le_exp (by positivity)
    have h2 : ‖x‖^2 ≤ b⁻¹ * exp (b * ‖x‖^2) :=
      (le_inv_mul_iff₀ hb).mpr (by linarith)
    nlinarith [sq_nonneg (‖x‖ - 1)]
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ density τ x from (exp_pos _).le)).trans
  apply le_of_eq
  rw [mul_left_comm, mul_assoc (1 + b⁻¹), density, ← exp_add, ← exp_add]
  congr 2
  unfold b
  ring

lemma density_deriv (x v : Space n) :
    fderiv ℝ (density τ) x v = -(1 / (2 * τ)) * (density τ x * ⟪x,v⟫) := by
  unfold density
  rw [((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / (4 * τ)))).sub_const
    (logFactor n τ)).exp).fderiv]
  simp [two_smul]
  ring

lemma gamma_parts (ht : 0 < τ) {g : Space n → ℝ} (hg : Differentiable ℝ g)
    {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (v : Space n)
    (hd : Integrable (fun x => fderiv ℝ g x v) (gamma n τ)) :
    (∫ x, ⟪x,v⟫ * g x ∂gamma n τ) =
      2 * τ * ∫ x, fderiv ℝ g x v ∂gamma n τ := by
  let := probability n ht
  have h1 : Integrable (fun x => ⟪x,v⟫) (gamma n τ) := by
    apply ((gamma_first_moment n ht).mul_const ‖v‖).mono'
    · fun_prop
    exact ae_of_all _ fun x => norm_inner_le_norm x v
  have h2 := integrable_gamma.mp (h1.mul_bdd hg.continuous.aestronglyMeasurable
    (ae_of_all _ hB))
  have h3 := integrable_gamma.mp (Integrable.of_bound (μ := gamma n τ)
    hg.continuous.aestronglyMeasurable B (ae_of_all _ hB))
  have h4 : Integrable (fun x => fderiv ℝ (density τ) x v * g x) := by
    simp only [density_deriv, mul_assoc]
    exact h2.const_mul _
  have hf : Differentiable ℝ (density (n := n) τ) := by
    unfold density
    exact (((differentiable_const _).mul (differentiable_id.norm_sq ℝ)).sub
      (differentiable_const _)).exp
  rw [integral_gamma, integral_gamma, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    h4 (integrable_gamma.mp hd) h3 (fun x _ => hf x) (fun x _ => hg x)]
  simp only [density_deriv, mul_assoc, integral_const_mul]
  field_simp

/-- Orthogonal involution with first coordinate the Ornstein–Uhlenbeck mixture. -/
def reflectMix (a b : ℝ) : Space n × Space n →ₗ[ℝ] Space n × Space n where
  toFun z := (a • z.1 + b • z.2, b • z.1 - a • z.2)
  map_add' := by intros; simp [smul_add]; constructor <;> abel
  map_smul' := by intros; ext1 <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply] <;> module

private lemma reflectMix_sq {a b : ℝ} (hab : a^2 + b^2 = 1) :
    (reflectMix (n := n) a b) ^ 2 = 1 := by
  apply LinearMap.ext
  intro z
  rw [pow_two]
  change (a • (a • z.1 + b • z.2) + b • (b • z.1 - a • z.2),
    b • (a • z.1 + b • z.2) - a • (b • z.1 - a • z.2)) = z
  ext1

  · conv_rhs => rw [← one_smul ℝ z.1, ← hab]
    dsimp
    module

  · conv_rhs => rw [← one_smul ℝ z.2, ← hab]
    dsimp
    module

private lemma reflect_density {a b : ℝ} (hab : a^2 + b^2 = 1) (x y : Space n) :
    density τ (a • x + b • y) * density τ (b • x - a • y) =
      density τ x * density τ y := by
  unfold density
  rw [← exp_add, ← exp_add, norm_add_sq_real, norm_sub_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  congr 1
  linear_combination -(1 / (4 * τ)) * (‖x‖^2 + ‖y‖^2) * hab

lemma reflect_preserving {a b : ℝ} (hab : a^2 + b^2 = 1) :
    MeasurePreserving (reflectMix a b) ((gamma n τ).prod (gamma n τ))
      ((gamma n τ).prod (gamma n τ)) := by
  let R := reflectMix (n := n) a b
  let μ := (volume : Measure (Space n)).prod (volume : Measure (Space n))
  have hm : Measurable R := R.continuous_of_finiteDimensional.measurable
  have hd : (LinearMap.det R)^2 = 1 := by
    rw [← map_pow, show R ^ 2 = 1 from reflectMix_sq hab, map_one]
  have hv : MeasurePreserving R μ μ := by
    refine ⟨hm, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ (show LinearMap.det R ≠ 0 by
      intro h; rw [h] at hd; norm_num at hd)]
    rcases sq_eq_one_iff.mp hd with h | h <;> simp [h]
  let d := fun x : Space n => ENNReal.ofReal (density τ x)
  let D := fun z : Space n × Space n => d z.1 * d z.2
  have hd' : Measurable d := by unfold d density; fun_prop
  have hD : Measurable D := (hd'.comp measurable_fst).mul (hd'.comp measurable_snd)
  have e (z : Space n × Space n) : D (R z) = D z := by
    unfold D d
    rw [← ENNReal.ofReal_mul (show 0 ≤ density τ (R z).1 from (exp_pos _).le),
        ← ENNReal.ofReal_mul (show 0 ≤ density τ z.1 from (exp_pos _).le)]
    exact congrArg ENNReal.ofReal (reflect_density hab z.1 z.2 (τ := τ))
  unfold gamma
  rw [prod_withDensity hd' hd']
  refine ⟨hm, ?_⟩
  change Measure.map R (μ.withDensity D) = μ.withDensity D
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  simpa only [e] using hv.setLIntegral_comp_preimage hs hD

section Interpolation

variable {h : Space n → ℝ} {l B : ℝ}

structure Regular (h : Space n → ℝ) (l B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  pos : 0 < l
  lower : ∀ x, l ≤ h x
  upper : ∀ x, h x ≤ B
  grad : ∀ x, ‖fderiv ℝ h x‖ ≤ B

/-- Use cos t = exp(-s) to include both endpoints of the interpolation. -/
def blend (t : ℝ) (x y : Space n) := cos t • x + sin t • y
def velocity (t : ℝ) (x y : Space n) := sin t • x - cos t • y
def avg (τ : ℝ) (h : Space n → ℝ) (t : ℝ) (x : Space n) :=
  ∫ y, h (blend t x y) ∂gamma n τ

namespace Regular

variable (r : Regular h l B) (ht : 0 < τ) (t : ℝ) (x : Space n)
include r
lemma Bpos : 0 < B := r.pos.trans_le ((r.lower 0).trans (r.upper _))
lemma positive (z : Space n) : 0 < h z := r.pos.trans_le (r.lower z)

include ht

lemma hint : Integrable (fun y => h (blend t x y)) (gamma n τ) := by
  let := probability n ht
  apply Integrable.of_bound (r.smooth.continuous.comp (show Continuous (blend t x) by
    unfold blend; fun_prop)).aestronglyMeasurable B
  exact ae_of_all _ fun y => (Real.norm_of_nonneg (r.positive _).le).trans_le (r.upper _)

lemma range : avg τ h t x ∈ Set.Icc l B := by
  let := probability n ht
  constructor
  · simpa [avg] using integral_mono (integrable_const l) (r.hint ht t x) (fun y => r.lower _)
  · simpa [avg] using integral_mono (r.hint ht t x) (integrable_const B) (fun y => r.upper _)

lemma spatial :
    HasFDerivAt (avg τ h t)
      (∫ y, cos t • fderiv ℝ h (blend t x y) ∂gamma n τ) x := by
  let := probability n ht
  have hd := r.smooth.continuous_fderiv (by simp)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => h (blend t x y)) (F' := fun x y => cos t • fderiv ℝ h (blend t x y))
    (bound := fun _ => B) (s := Set.univ) univ_mem
    (.of_forall fun z => (r.hint ht t z).aestronglyMeasurable) (r.hint ht t x)
  · unfold blend; fun_prop
  · refine ae_of_all _ fun y z _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one t)).trans (r.grad _)
  · exact integrable_const _
  · refine ae_of_all _ fun y z _ => ?_
    have hh := (r.smooth.differentiable (by simp) (blend t z y)).hasFDerivAt
    have he := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (cos t)).add_const (sin t • y)
    exact (hh.comp z he).congr_fderiv (by ext; simp)

def speed (h : Space n → ℝ) (t : ℝ) (x y : Space n) :=
  fderiv ℝ h (blend t x y) (-velocity t x y)

omit ht in
lemma speed_le (y : Space n) : ‖speed h t x y‖ ≤ B * (‖x‖ + ‖y‖) := by
  apply ((fderiv ℝ h _).le_opNorm _).trans
  apply mul_le_mul (r.grad _) _ (norm_nonneg _) r.Bpos.le
  rw [norm_neg]
  unfold velocity
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one t))
    (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one t))

lemma temporal :
    Integrable (speed h t x) (gamma n τ) ∧
    HasDerivAt (fun s => avg τ h s x) (∫ y, speed h t x y ∂gamma n τ) t := by
  let := probability n ht
  have hd := r.smooth.continuous_fderiv (by simp)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => h (blend s x y)) (F' := fun s => speed h s x)
    (bound := fun y => B * (‖x‖ + ‖y‖)) (s := Set.univ) univ_mem
    (.of_forall fun s => (r.hint ht s x).aestronglyMeasurable) (r.hint ht t x)
  · unfold speed blend velocity; fun_prop
  · exact ae_of_all _ fun y s _ => r.speed_le s x y
  · exact ((integrable_const _).add (gamma_first_moment n ht)).const_mul _
  · refine ae_of_all _ fun y s _ => ?_
    have he : HasDerivAt (fun u => blend u x y) (-velocity s x y) s := by
      simpa [Pi.add_def, blend, velocity, sub_eq_add_neg, neg_smul, add_comm] using
        ((hasDerivAt_cos s).smul_const x).add ((hasDerivAt_sin s).smul_const y)
    exact (r.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s he

lemma avg_cont : Continuous (avg τ h t) := continuous_iff_continuousAt.mpr fun x =>
  (r.spatial ht t x).continuousAt

lemma avg_pos : 0 < avg τ h t x := r.pos.trans_le (r.range ht t x).1

def weight (τ : ℝ) (h : Space n → ℝ) (t : ℝ) (x : Space n) :=
  1 + log (avg τ h t x)

lemma weight_bound : ∃ C : ℝ, ∀ s x, ‖weight τ h s x‖ ≤ C := by
  have hc : ContinuousOn (fun u : ℝ => 1 + log u) (Set.Icc l B) :=
    continuousOn_const.add (continuousOn_id.log fun u hu => (r.pos.trans_le hu.1).ne')
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨C, fun s z => hC _ (r.range ht s z)⟩

lemma weight_cont : Continuous (weight τ h t) :=
  continuous_const.add ((r.avg_cont ht t).log fun x => (r.avg_pos ht t x).ne')

def entropy (τ : ℝ) (h : Space n → ℝ) (t : ℝ) :=
  ∫ x, avg τ h t x * log (avg τ h t x) ∂gamma n τ

def rate (τ : ℝ) (h : Space n → ℝ) (t : ℝ) (x : Space n) :=
  (∫ y, speed h t x y ∂gamma n τ) * weight τ h t x

lemma entropy_deriv : HasDerivAt (entropy τ h) (∫ x, rate τ h t x ∂gamma n τ) t := by
  let := probability n ht
  obtain ⟨C,hC⟩ := r.weight_bound ht
  have hc (s : ℝ) := continuous_mul_log.comp (r.avg_cont ht s)
  have hi := gamma_first_moment n ht
  have hi' (z : Space n) : Integrable (fun y => B * (‖z‖ + ‖y‖)) (gamma n τ) :=
    ((integrable_const _).add hi).const_mul _
  have hd := r.smooth.continuous_fderiv (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gamma n τ)
    (F := fun s z => avg τ h s z * log (avg τ h s z)) (F' := rate τ h)
    (bound := fun z => B * (‖z‖ + ∫ y, ‖y‖ ∂gamma n τ) * C)
    (s := Set.univ) univ_mem (.of_forall fun s => (hc s).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_).2
  · obtain ⟨D,hD⟩ := (isCompact_Icc (a := l) (b := B)).exists_bound_of_continuousOn
      continuous_mul_log.continuousOn
    exact Integrable.of_bound (hc t).aestronglyMeasurable D (ae_of_all _ fun z =>
      hD _ (r.range ht t z))
  · have hs : Continuous (Function.uncurry (speed h t)) := by
      unfold Function.uncurry speed blend velocity; fun_prop
    exact (hs.stronglyMeasurable.integral_prod_right.mul
      (r.weight_cont ht t).stronglyMeasurable).aestronglyMeasurable
  · refine ae_of_all _ fun z s _ => ?_
    unfold rate
    rw [norm_mul]
    have hn := norm_integral_le_of_norm_le (μ := gamma n τ) (hi' z)
      (ae_of_all _ (r.speed_le s z))
    rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const] at hn
    simp only [probReal_univ, one_smul] at hn
    exact mul_le_mul hn (hC s z) (norm_nonneg _) ((norm_nonneg _).trans hn)
  · exact ((hi.add (integrable_const _)).const_mul _).mul_const _
  · refine ae_of_all _ fun z s _ => ?_
    have d := (r.temporal ht s z).2
    have hp := (r.avg_pos ht s z).ne'
    convert (d.mul (d.log hp)) using 1
    unfold rate weight
    field_simp
    ring

def sizeAvg (τ : ℝ) (h : Space n → ℝ) (t : ℝ) (x : Space n) :=
  ∫ y, ‖fderiv ℝ h (blend t x y)‖ ∂gamma n τ

lemma size_int : Integrable (fun y => ‖fderiv ℝ h (blend t x y)‖) (gamma n τ) := by
  let := probability n ht
  have hd := r.smooth.continuous_fderiv (by simp)
  refine Integrable.of_bound ?_ B (ae_of_all _ fun y => ?_)
  · unfold blend; fun_prop
  · rw [norm_norm]; exact r.grad _

lemma size_range : sizeAvg τ h t x ∈ Set.Icc (0 : ℝ) B := by
  let := probability n ht
  refine ⟨integral_nonneg (fun _ => norm_nonneg _), ?_⟩
  simpa [sizeAvg] using integral_mono (r.size_int ht t x) (integrable_const B) (fun y => r.grad _)

lemma size_meas : StronglyMeasurable (sizeAvg τ h t) := by
  let := probability n ht
  have hd := r.smooth.continuous_fderiv (by simp)
  apply StronglyMeasurable.integral_prod_right
  unfold Function.uncurry blend
  fun_prop

lemma avg_grad :
    ‖fderiv ℝ (avg τ h t) x‖ ≤ |cos t| * sizeAvg τ h t x := by
  rw [(r.spatial ht t x).fderiv]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul, Real.norm_eq_abs, integral_const_mul, sizeAvg, le_refl]

def major (τ : ℝ) (h : Space n → ℝ) (t : ℝ) (x z : Space n) :=
  |sin t| * |cos t| * (sizeAvg τ h t x / avg τ h t x) * ‖fderiv ℝ h z‖

lemma major_le (z : Space n) : ‖major τ h t x z‖ ≤
    |sin t| * |cos t| * (B / l) * B := by
  have ha := r.avg_pos ht t x
  have hb := (r.size_range ht t x).1
  have hp := r.pos
  have hB := r.Bpos
  unfold major
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  · exact (r.size_range ht t x).2
  · exact (r.range ht t x).1
  · exact r.grad _

def dir (h : Space n → ℝ) (z : Space n) :=
  (toDual ℝ (Space n)).symm (fderiv ℝ h z)

lemma weight_diff : Differentiable ℝ (fun y => weight τ h t (blend t x y)) := by
  have hd : Differentiable ℝ (avg τ h t) := fun y => (r.spatial ht t y).differentiableAt
  exact differentiable_const _ |>.add ((hd.comp (show Differentiable ℝ (blend t x) by
    unfold blend; fun_prop)).log (fun y => (r.avg_pos ht t _).ne'))

lemma weight_grad (y : Space n) :
    ‖fderiv ℝ (fun u => weight τ h t (blend t x u)) y (dir h x)‖ ≤
      major τ h t (blend t x y) x := by
  let z := blend t x y
  have hp := r.avg_pos ht t z
  have hd : HasFDerivAt (blend t x) ((sin t) • ContinuousLinearMap.id ℝ (Space n)) y :=
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (sin t)).const_add _
  have h0 : HasFDerivAt (avg τ h t) (fderiv ℝ (avg τ h t) z) (blend t x y) :=
    (r.spatial ht t z).differentiableAt.hasFDerivAt
  have hc := h0.comp y hd
  have he := ((hc.log (r.avg_pos ht t (blend t x y)).ne').const_add (1 : ℝ)).fderiv
  simp only [Function.comp_def] at he
  unfold weight
  rw [he]
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (r.avg_pos ht t (blend t x y))]
  have hdir : ‖dir h x‖ = ‖fderiv ℝ h x‖ := (toDual ℝ (Space n)).symm.norm_map _
  have hh := ((fderiv ℝ (avg τ h t) z).le_opNorm (dir h x)).trans
    (mul_le_mul_of_nonneg_right (r.avg_grad ht t z) (norm_nonneg _))
  rw [hdir] at hh
  unfold major
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg (sin t)))
    (inv_nonneg.mpr hp.le)).trans
  exact le_of_eq (by unfold z; ring)

lemma major_rot_int : Integrable (fun y => major τ h t (blend t x y) x) (gamma n τ) := by
  let := probability n ht
  have hm := (r.size_meas ht t).measurable
  have hc := r.avg_cont ht t
  refine Integrable.of_bound ?_ _ (ae_of_all _ fun y => r.major_le ht t (blend t x y) x)
  unfold major blend
  apply Measurable.aestronglyMeasurable
  fun_prop

/-- In reflected coordinates the velocity is the second Gaussian variable.
Integration by parts transfers its derivative to the logarithmic weight. -/
lemma rate_rot_le :
    (∫ y, fderiv ℝ h x y * weight τ h t (blend t x y) ∂gamma n τ) ≤
      2 * τ * ∫ y, major τ h t (blend t x y) x ∂gamma n τ := by
  obtain ⟨C,hC⟩ := r.weight_bound ht
  have hi := r.major_rot_int ht t x
  have hd : Integrable (fun y =>
      fderiv ℝ (fun u => weight τ h t (blend t x u)) y (dir h x)) (gamma n τ) :=
    hi.mono' (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable
      (ae_of_all _ (r.weight_grad ht t x))
  have e (y : Space n) : fderiv ℝ h x y = ⟪y, dir h x⟫ := by
    rw [real_inner_comm]
    exact toDual_symm_apply.symm
  simp_rw [e]
  rw [gamma_parts ht (r.weight_diff ht t x) (fun y => hC _ _) _ hd]
  exact mul_le_mul_of_nonneg_left (integral_mono hd hi (fun y =>
    (le_abs_self _).trans (r.weight_grad ht t x y))) (by positivity)

def info (h : Space n → ℝ) (z : Space n) := ‖fderiv ℝ h z‖ ^ 2 / h z

omit ht in
lemma info_cont : Continuous (info h) :=
  ((r.smooth.continuous_fderiv (by simp)).norm.pow 2).div r.smooth.continuous
    (fun z => (r.positive z).ne')

omit ht in
lemma info_bound (z : Space n) : ‖info h z‖ ≤ B ^ 2 / l := by
  have hz := r.positive z
  unfold info
  rw [Real.norm_of_nonneg (by positivity)]
  have := r.pos
  gcongr
  · exact r.grad _
  · exact r.lower _

/-- Weighted Cauchy–Schwarz by integrating a completed square. -/
lemma info_cs :
    sizeAvg τ h t x ^ 2 / avg τ h t x ≤ ∫ y, info h (blend t x y) ∂gamma n τ := by
  let := probability n ht
  let a := sizeAvg τ h t x / avg τ h t x
  have hc := r.info_cont
  have hi : Integrable (fun y => info h (blend t x y)) (gamma n τ) := by
    refine Integrable.of_bound ?_ _ (ae_of_all _ fun y => r.info_bound _)
    unfold blend; fun_prop
  have e (y : Space n) : 2*a*‖fderiv ℝ h (blend t x y)‖ - a^2*h (blend t x y) ≤
      info h (blend t x y) := by
    unfold info
    rw [le_div_iff₀ (r.positive _)]
    nlinarith [sq_nonneg (‖fderiv ℝ h (blend t x y)‖ - a * h (blend t x y))]
  have hj := (r.size_int ht t x).const_mul (2*a)
  have hk := (r.hint ht t x).const_mul (a^2)
  have hn := integral_mono (hj.sub hk) hi (fun y => e y)
  simp only [Pi.sub_apply, integral_sub hj hk, integral_const_mul] at hn
  apply le_trans (le_of_eq _) hn
  have hp := (r.avg_pos ht t x).ne'
  change _ = 2*a*sizeAvg τ h t x - a^2*avg τ h t x
  unfold a
  field_simp
  ring

omit r ht in
lemma reflected {F G : Space n × Space n → ℝ}
    (hF : Integrable F ((gamma n τ).prod (gamma n τ)))
    (hG : Integrable G ((gamma n τ).prod (gamma n τ)))
    (h : ∀ x, (∫ y, F (blend t x y, velocity t x y) ∂gamma n τ) ≤
      ∫ y, G (blend t x y, velocity t x y) ∂gamma n τ)
    [IsProbabilityMeasure (gamma n τ)] :
    (∫ z, F z ∂(gamma n τ).prod (gamma n τ)) ≤
      ∫ z, G z ∂(gamma n τ).prod (gamma n τ) := by
  have hp := reflect_preserving (n := n) (τ := τ) (cos_sq_add_sin_sq t)
  have hf := hp.integrable_comp_of_integrable hF
  have hg := hp.integrable_comp_of_integrable hG
  have aux (K : Space n × Space n → ℝ)
      (hk : Integrable K ((gamma n τ).prod (gamma n τ))) :
      (∫ z, K z ∂(gamma n τ).prod (gamma n τ)) =
        ∫ z, K (reflectMix (cos t) (sin t) z) ∂(gamma n τ).prod (gamma n τ) := by
    have hm := hk.aestronglyMeasurable
    rw [← hp.map_eq] at hm
    simpa only [hp.map_eq] using integral_map hp.measurable.aemeasurable hm
  simp only [Function.comp_def] at hf hg
  rw [aux F hF, aux G hG, integral_prod _ hf, integral_prod _ hg]
  exact integral_mono hf.integral_prod_left hg.integral_prod_left h

def flux (τ : ℝ) (h : Space n → ℝ) (t : ℝ) (p : Space n × Space n) :=
  -(speed h t p.1 p.2 * weight τ h t p.1)

def cap (τ : ℝ) (h : Space n → ℝ) (t : ℝ) (p : Space n × Space n) :=
  2 * τ * major τ h t p.1 (blend t p.1 p.2)

lemma flux_int : Integrable (flux τ h t) ((gamma n τ).prod (gamma n τ)) := by
  let := probability n ht
  have hi := gamma_first_moment n ht
  obtain ⟨C,hC⟩ := r.weight_bound ht
  have hd := r.smooth.continuous_fderiv (by simp)
  have hc := r.weight_cont ht t
  have hs : Integrable (fun p : Space n × Space n => speed h t p.1 p.2)
      ((gamma n τ).prod (gamma n τ)) := by
    apply (((hi.comp_fst _).add (hi.comp_snd _)).const_mul B).mono'
    · unfold speed blend velocity; fun_prop
    exact ae_of_all _ fun p => r.speed_le t p.1 p.2
  exact (hs.mul_bdd (hc.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun p => hC _ p.1)).neg

lemma cap_int : Integrable (cap τ h t) ((gamma n τ).prod (gamma n τ)) := by
  let := probability n ht
  have hd := r.smooth.continuous_fderiv (by simp)
  have hc := r.avg_cont ht t
  have hm := (r.size_meas ht t).measurable
  apply Integrable.const_mul
  refine Integrable.of_bound ?_ _ (ae_of_all _ fun p => r.major_le ht t p.1 (blend t p.1 p.2))
  apply Measurable.aestronglyMeasurable
  unfold major blend
  fun_prop

omit r ht in
lemma flip (y : Space n) :
    blend t (blend t x y) (velocity t x y) = x ∧
    velocity t (blend t x y) (velocity t x y) = y := by
  have e := congrArg (fun L : Space n × Space n →ₗ[ℝ] Space n × Space n => L (x,y))
    (reflectMix_sq (cos_sq_add_sin_sq t))
  rw [sq] at e
  exact Prod.mk.inj e

lemma flux_cap :
    (∫ z, flux τ h t z ∂(gamma n τ).prod (gamma n τ)) ≤
    (∫ z, cap τ h t z ∂(gamma n τ).prod (gamma n τ)) := by
  let := probability n ht
  apply reflected t (r.flux_int ht t) (r.cap_int ht t)
  intro z
  simp only [flux, speed, cap, (flip t z _).1, (flip t z _).2, map_neg, neg_mul,
    neg_neg, integral_const_mul]
  exact r.rate_rot_le ht t z

lemma cap_info :
    (∫ z, cap τ h t z ∂(gamma n τ).prod (gamma n τ)) ≤
    2 * τ * (|sin t| * |cos t|) * ∫ z, info h z ∂gamma n τ := by
  let := probability n ht
  let K := 2 * τ * (|sin t| * |cos t|)
  let G := fun p : Space n × Space n => K * info h (blend t p.1 p.2)
  let F := fun p : Space n × Space n => K * info h p.1
  let μ := (gamma n τ).prod (gamma n τ)
  have hc := r.info_cont
  have hi : Integrable (info h) (gamma n τ) :=
    Integrable.of_bound hc.aestronglyMeasurable _ (ae_of_all _ r.info_bound)
  have hF : Integrable F μ := (hi.comp_fst _).const_mul K
  have hG : Integrable G μ := by
    apply Integrable.const_mul
    refine Integrable.of_bound ?_ _ (ae_of_all _ fun p => r.info_bound (blend t p.1 p.2))
    unfold blend; fun_prop
  have hinv : (∫ z, G z ∂μ) ≤ ∫ z, F z ∂μ := by
    -- Compare the reflected and original integrals via invariance.
    have hp := reflect_preserving (n := n) (τ := τ) (cos_sq_add_sin_sq t)
    have hm := hF.aestronglyMeasurable
    unfold μ at hm
    rw [← hp.map_eq] at hm
    have he := integral_map hp.measurable.aemeasurable hm
    rw [hp.map_eq] at he
    exact he.symm.le
  have he : (∫ z, F z ∂μ) = K * ∫ z, info h z ∂gamma n τ := by
    unfold F μ
    rw [integral_const_mul, integral_fun_fst]
    simp
  apply le_trans _ (hinv.trans he.le)
  rw [integral_prod _ (r.cap_int ht t), integral_prod _ hG]
  apply integral_mono (r.cap_int ht t).integral_prod_left hG.integral_prod_left
  intro z
  simp only [cap, major, G, integral_const_mul]
  have hp : 0 ≤ K := by unfold K; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (r.info_cs ht t z) hp)
  apply le_of_eq
  unfold K sizeAvg
  ring

lemma rate_le :
    -(∫ x, rate τ h t x ∂gamma n τ) ≤
      2 * τ * (|sin t| * |cos t|) * ∫ z, info h z ∂gamma n τ := by
  let := probability n ht
  have e := (r.flux_cap ht t).trans (r.cap_info ht t)
  rw [integral_prod _ (r.flux_int ht t)] at e
  simpa only [flux, integral_neg, integral_mul_const, rate] using e

/-- Entropy plus τ sin²(t) times the initial Fisher information is increasing. -/
lemma conclusion (hn : (∫ z, h z ∂gamma n τ) = 1) :
    (∫ z, h z * log (h z) ∂gamma n τ) ≤ τ * ∫ z, info h z ∂gamma n τ := by
  let := probability n ht
  let I := ∫ z, info h z ∂gamma n τ
  let Q := fun s => entropy τ h s + τ * sin s ^ 2 * I
  have hd (s : ℝ) : HasDerivAt Q
      ((∫ z, rate τ h s z ∂gamma n τ) + τ * (2 * sin s * cos s) * I) s := by
    simpa [Q, Pi.add_def] using (r.entropy_deriv ht s).add
      ((((hasDerivAt_sin s).pow 2).const_mul τ).mul_const I)
  have hm : MonotoneOn Q (Set.Icc 0 (π/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
    intro s hs
    have he := interior_subset hs
    have h1 := sin_nonneg_of_nonneg_of_le_pi he.1 (he.2.trans (half_le_self pi_pos.le))
    have h2 := cos_nonneg_of_mem_Icc (show s ∈ Set.Icc (-(π / 2)) (π / 2) from
      ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans he.1, he.2⟩)
    have hr := r.rate_le ht s
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at hr
    unfold I
    linarith
  have e := hm (Set.left_mem_Icc.mpr pi_div_two_pos.le)
    (Set.right_mem_Icc.mpr pi_div_two_pos.le) pi_div_two_pos.le
  simpa [Q, entropy, avg, blend, hn, I] using e

end Regular
end Interpolation

theorem logSobolev : Specs.IndexGeometry.GEO12.Gaussian.logSobolev := by
  rintro n τ ht h hh ⟨l,B,hl,hb⟩ hn
  have r : Regular h l B :=
    ⟨hh, hl, fun x => (hb x).1, fun x => (hb x).2.1, fun x => (hb x).2.2.1⟩
  exact r.conclusion ht hn

theorem euclideanW : Specs.IndexGeometry.GEO12.Gaussian.euclideanW :=
  euclideanW_of_logSobolev logSobolev

end IndexGeometry.GEO12.Gaussian
