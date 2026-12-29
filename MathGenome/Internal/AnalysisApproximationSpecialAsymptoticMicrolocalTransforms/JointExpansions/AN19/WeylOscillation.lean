import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.WeylOscillation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# The oscillatory Weyl product (AN19-D02-03)

The compact integral is unchanged by directional integrations by parts,
first in w and then in v. The resulting weights give an integrable bound
after any prescribed number of derivatives, even with polynomial growth.

We freeze both symbols at h and vary only the displacement t. The derivative
of the resulting action is the action on the mixed differential operator
times 1/(2i). Fourier inversion evaluates the action at zero. Iterating the
mean value estimate gives a bound for the normalized Taylor remainder as a
linear functional on two-point amplitudes. Diagonal translations then yield
the estimates for all phase derivatives.
-/

noncomputable section
open MeasureTheory Filter Topology Module
open scoped ContDiff
namespace JointExpansions.AN19.WeylOscillation

abbrev weylProduct : Expected.productType := @product
variable {d : ℕ}

theorem scaled_cutoff (f : PairSpace d → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (ho : f =ᶠ[𝓝 0] fun _ => 1) :
    IsCutoff (fun R p => f (R⁻¹ • p)) := by
  refine ⟨fun R hR => ⟨hf.comp (show ContDiff ℝ ∞ (fun p : PairSpace d => R⁻¹ • p) by fun_prop),
    hc.comp_smul (inv_ne_zero (by linarith : R ≠ 0))⟩, ?_, ?_⟩
  · intro k
    obtain ⟨C, _, hC⟩ := hc.exists_bound_iteratedFDeriv hf k
    refine ⟨C, fun R hR p => ?_⟩
    let L := R⁻¹ • ContinuousLinearMap.id ℝ (PairSpace d)
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖R⁻¹ • x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
      exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) (norm_nonneg _)
    change ‖iteratedFDeriv ℝ k (f ∘ L) p‖ ≤ C
    rw [L.iteratedFDeriv_comp_right hf p (by exact_mod_cast le_top)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    apply le_trans _ (hC k le_rfl (L p))
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simp only [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL)
  · intro k p
    have ht : Tendsto (fun R : ℝ => R⁻¹ • p) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.smul_const p : Tendsto
        (fun R : ℝ => R⁻¹ • p) atTop (𝓝 ((0 : ℝ) • p)))
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually ho.eventuallyEq_nhds] with R hR
    have he : (fun q => f (R⁻¹ • q)) =ᶠ[𝓝 p] fun _ => 1 :=
      hR.comp_tendsto ((continuous_id.const_smul R⁻¹).tendsto p)
    exact (he.iteratedFDeriv ℝ k).eq_of_nhds.symm

theorem exists_cutoff (d : ℕ) : ∃ χ : ℝ → PairSpace d → ℂ, IsCutoff χ := by
  let e := @toEuclidean (PairSpace d) _ _ _
  let c : ContDiffBump (e 0) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨_, scaled_cutoff (Complex.ofRealCLM ∘ c ∘ e)
    (Complex.ofRealCLM.contDiff.comp (c.contDiff.comp e.contDiff))
    ((c.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left rfl) ?_⟩
  filter_upwards [c.eventuallyEq_one.comp_tendsto (e.continuous.tendsto 0)] with x hx
  change c (e x) = 1 at hx
  simp [hx]

theorem HasProduct.unique {a b c c' : Family d} (hc : HasProduct a b c)
    (hc' : HasProduct a b c') : c = c' := by
  obtain ⟨χ, hχ⟩ := exists_cutoff d
  funext h z
  exact tendsto_nhds_unique (hc χ hχ h z) (hc' χ hχ h z)

theorem HasProduct.eq_product {a b c : Family d} (hc : HasProduct a b c) :
    c = product a b :=
  hc.unique (Classical.epsilon_spec (show ∃ u, HasProduct a b u from ⟨c, hc⟩))

theorem expansion_eq (a b : Family d) (J : ℕ) (h : SemiParam) (z : Phase d) :
    product a b h z = polynomial J a b h z + (h.val : ℂ) ^ J * remainder J a b h z := by
  have hn := pow_ne_zero J (Complex.ofReal_ne_zero.mpr h.property.1.ne')
  rw [remainder, mul_div_cancel₀ _ hn, add_sub_cancel]

/-! ## Integration by parts on compact amplitudes -/

def wave (p : PairSpace d) : ℂ :=
  Complex.exp (-Complex.I * (phaseDot p.1 p.2 : ℂ))

lemma wave_smooth : ContDiff ℝ ∞ (wave (d := d)) := by
  unfold wave phaseDot dot
  apply ContDiff.cexp
  apply ContDiff.mul contDiff_const
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.add <;> apply ContDiff.inner <;> fun_prop

lemma wave_deriv (p : PairSpace d) (u : Phase d) :
    fderiv ℝ wave p (u, 0) = wave p * (-Complex.I * (phaseDot u p.2 : ℂ)) := by
  rw [← (wave_smooth.differentiable (by simp) p).lineDeriv_eq_fderiv]
  apply HasLineDerivAt.lineDeriv
  change HasDerivAt (fun t : ℝ => wave (p + t • (u, (0 : Phase d)))) _ 0
  have he : ∀ t : ℝ, phaseDot (p + t • (u, (0 : Phase d))).1
      (p + t • (u, (0 : Phase d))).2 = phaseDot p.1 p.2 + t * phaseDot u p.2 := by
    intro t
    simp [phaseDot, dot, inner_add_left, real_inner_smul_left]
    ring
  unfold wave
  simp only [he]
  have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (phaseDot u p.2)).const_add
    (phaseDot p.1 p.2)).ofReal_comp
  simpa using (h.const_mul (-Complex.I)).cexp

lemma integrate_direction (f : PairSpace d → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (u : Phase d) :
    (∫ p, wave p * ((phaseDot u p.2 : ℂ) * f p) ∂volume.prod volume) =
    -Complex.I * ∫ p, wave p * fderiv ℝ f p (u, 0) ∂volume.prod volume := by
  have hw := (wave_smooth (d := d))
  have hw' := (hw.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (u, (0 : Phase d))))
  have hf' := (hf.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (u, (0 : Phase d))))
  have hfc : HasCompactSupport (fun p => fderiv ℝ f p (u, 0)) :=
    (hc.fderiv ℝ).comp_left (g := fun L : PairSpace d →L[ℝ] ℂ => L (u, 0)) rfl
  let : Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have : Measure.IsAddHaarMeasure ((volume : Measure (Phase d)).prod (volume : Measure (Phase d))) := by
    apply Measure.prod.instIsAddHaarMeasure
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Phase d)).prod (volume : Measure (Phase d))) (f := wave) (g := f) (v := (u, 0))
    ((hw'.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hw.continuous.mul hf').integrable_of_hasCompactSupport hfc.mul_left)
    ((hw.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun p _ => hw.differentiable (by simp) p) (fun p _ => hf.differentiable (by simp) p)
  rw [h, mul_neg, ← integral_const_mul, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  rw [wave_deriv]
  linear_combination (wave p * (phaseDot u p.2 : ℂ) * f p) * Complex.I_sq

def moment : List (Phase d) → Phase d → ℂ
  | [], _ => 1
  | u :: us, w => phaseDot u w * moment us w

lemma moment_smooth (us : List (Phase d)) : ContDiff ℝ ∞ (moment us) := by
  induction us with
  | nil => exact contDiff_const
  | cons u us ih =>
    have hl : ContDiff ℝ ∞ (fun w => phaseDot u w) := by
      unfold phaseDot dot
      apply ContDiff.add <;> apply ContDiff.inner <;> fun_prop
    exact (Complex.ofRealCLM.contDiff.comp hl).mul ih

def dv (u : Phase d) (f : PairSpace d → ℂ) (p : PairSpace d) : ℂ :=
  fderiv ℝ f p (u, 0)

lemma dv_mul_rightVar {f : PairSpace d → ℂ} (hf : ContDiff ℝ ∞ f)
    {g : Phase d → ℂ} (hg : ContDiff ℝ ∞ g) (u : Phase d) (p : PairSpace d) :
    dv u (fun q => g q.2 * f q) p = g p.2 * dv u f p := by
  have hd := ((hg.comp (contDiff_snd (E := Phase d))).mul hf).differentiable (by simp) p
  unfold dv
  simp only [Function.comp_apply] at hd
  rw [← hd.lineDeriv_eq_fderiv]
  have hl := (hf.differentiable (by simp) p).hasFDerivAt.hasLineDerivAt (u, (0 : Phase d))
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt at *
  simpa only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Function.comp_apply]
    using hl.const_mul (g p.2)

theorem integrate_moment (us : List (Phase d)) (f : PairSpace d → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ p, wave p * (moment us p.2 * f p) ∂volume.prod volume) =
    (-Complex.I) ^ us.length * ∫ p, wave p * (us.foldl (fun g u => dv u g) f) p
      ∂volume.prod volume := by
  induction us generalizing f with
  | nil => simp [moment]
  | cons u us ih =>
    have hd : ContDiff ℝ ∞ (dv u f) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc : HasCompactSupport (dv u f) :=
      (hc.fderiv ℝ).comp_left (g := fun L : PairSpace d →L[ℝ] ℂ => L (u, 0)) rfl
    have h := integrate_direction (fun p => moment us p.2 * f p)
      (((moment_smooth us).comp contDiff_snd).mul hf) hc.mul_left u
    change _ = -Complex.I * ∫ p, wave p * dv u (fun q => moment us q.2 * f q) p
      ∂volume.prod volume at h
    simp only [dv_mul_rightVar hf (moment_smooth us), ih _ hd hdc] at h
    simpa only [List.length_cons, List.foldl_cons, moment, pow_succ', mul_assoc] using h

lemma dv_smooth {f : PairSpace d → ℂ} (hf : ContDiff ℝ ∞ f) (u : Phase d) :
    ContDiff ℝ ∞ (dv u f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma dv_compact {f : PairSpace d → ℂ} (hc : HasCompactSupport f) (u : Phase d) :
    HasCompactSupport (dv u f) :=
  (hc.fderiv ℝ).comp_left (g := fun L : PairSpace d →L[ℝ] ℂ => L (u, 0)) rfl

def weight (u w : Phase d) : ℂ := (1 + (phaseDot u w : ℂ) ^ 2)⁻¹

lemma weight_ne (u w : Phase d) : 1 + (phaseDot u w : ℂ) ^ 2 ≠ 0 := by
  exact_mod_cast (by positivity : 1 + (phaseDot u w) ^ 2 ≠ 0)

lemma weight_smooth (u : Phase d) : ContDiff ℝ ∞ (weight u) := by
  have hl : ContDiff ℝ ∞ (fun w => phaseDot u w) := by
    unfold phaseDot dot
    apply ContDiff.add <;> apply ContDiff.inner <;> fun_prop
  exact (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hl).pow 2)).inv
    (weight_ne u)

def regularize (u : Phase d) (f : PairSpace d → ℂ) (p : PairSpace d) : ℂ :=
  weight u p.2 * (f p - dv u (dv u f) p)

lemma regularize_smooth {f : PairSpace d → ℂ} (hf : ContDiff ℝ ∞ f) (u : Phase d) :
    ContDiff ℝ ∞ (regularize u f) :=
  ((weight_smooth u).comp contDiff_snd).mul (hf.sub (dv_smooth (dv_smooth hf u) u))

lemma regularize_compact {f : PairSpace d → ℂ} (hc : HasCompactSupport f) (u : Phase d) :
    HasCompactSupport (regularize u f) :=
  (hc.sub (dv_compact (dv_compact hc u) u)).mul_left

lemma wave_integrable {f : PairSpace d → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun p => wave p * f p) (volume.prod volume) :=
  (wave_smooth.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left

theorem integral_regularize (u : Phase d) (f : PairSpace d → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ p, wave p * regularize u f p ∂volume.prod volume) =
    ∫ p, wave p * f p ∂volume.prod volume := by
  let g := fun p : PairSpace d => weight u p.2 * f p
  have hg : ContDiff ℝ ∞ g := ((weight_smooth u).comp contDiff_snd).mul hf
  have hgc : HasCompactSupport g := hc.mul_left
  have hd : dv u g = fun p => weight u p.2 * dv u f p :=
    funext (dv_mul_rightVar hf (weight_smooth u) u)
  have he : ∀ p, wave p * regularize u f p =
      wave p * g p - wave p * dv u (dv u g) p := by
    intro p
    rw [hd, dv_mul_rightVar (dv_smooth hf u) (weight_smooth u)]
    simp only [regularize, g, mul_sub]
  simp_rw [he]
  rw [integral_sub (wave_integrable hg hgc)
    (wave_integrable (dv_smooth (dv_smooth hg u) u) (dv_compact (dv_compact hgc u) u))]
  have h := integrate_moment [u,u] g hg hgc
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil,
    zero_add, Nat.reduceAdd, neg_sq, Complex.I_sq, neg_one_mul] at h
  rw [sub_eq_add_neg, ← h]
  have hm : ContDiff ℝ ∞ (fun p => moment [u,u] p.2 * g p) :=
    ((moment_smooth _).comp contDiff_snd).mul hg
  rw [← integral_add (wave_integrable hg hgc) (wave_integrable hm hgc.mul_left)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [moment, g, weight, mul_one]
  have hn := weight_ne u p.2
  field_simp

def passes (us : List (Phase d)) (f : PairSpace d → ℂ) :=
  us.foldl (fun g u => regularize u g) f

def oscillatory (f : PairSpace d → ℂ) : ℂ :=
  ∫ p, wave p * f p ∂volume.prod volume

lemma passes_spec (us : List (Phase d)) (f : PairSpace d → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (passes us f) ∧ HasCompactSupport (passes us f) ∧
      oscillatory (passes us f) = oscillatory f := by
  induction us generalizing f with
  | nil => exact ⟨hf, hc, rfl⟩
  | cons u us ih =>
    obtain ⟨hs, ht, he⟩ := ih _ (regularize_smooth hf u) (regularize_compact hc u)
    exact ⟨hs, ht, he.trans (integral_regularize u f hf hc)⟩

lemma oscillatory_swap (f : PairSpace d → ℂ) : oscillatory (f ∘ Prod.swap) = oscillatory f := by
  unfold oscillatory
  rw [← integral_prod_swap (fun p => wave p * f p)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Function.comp_apply, wave, phaseDot, Prod.fst_swap, Prod.snd_swap, dot]
  rw [real_inner_comm p.1.1 p.2.1, real_inner_comm p.1.2 p.2.2]

/-- First gain weights in v by differentiating in w, then gain weights in w. -/
def both (us vs : List (Phase d)) (f : PairSpace d → ℂ) :=
  passes vs (passes us (f ∘ Prod.swap) ∘ Prod.swap)

lemma swap_smooth {f : PairSpace d → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f ∘ Prod.swap) :=
  hf.comp (contDiff_snd.prodMk contDiff_fst)

lemma swap_compact {f : PairSpace d → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (f ∘ Prod.swap) :=
  hc.comp_homeomorph (Homeomorph.prodComm _ _)

theorem both_spec (us vs : List (Phase d)) (f : PairSpace d → ℂ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (both us vs f) ∧ HasCompactSupport (both us vs f) ∧
      oscillatory (both us vs f) = oscillatory f := by
  obtain ⟨hs, ht, he⟩ := passes_spec us _ (swap_smooth hf) (swap_compact hc)
  obtain ⟨hs', ht', he'⟩ := passes_spec vs _ (swap_smooth hs) (swap_compact ht)
  exact ⟨hs', ht', he'.trans ((oscillatory_swap _).trans (he.trans (oscillatory_swap f)))⟩

lemma norm_wave (p : PairSpace d) : ‖wave p‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem oscillatory_limit (us vs : List (Phase d)) (f : PairSpace d → ℂ)
    (hf : ContDiff ℝ ∞ f) (χ : ℝ → PairSpace d → ℂ) (hχ : IsCutoff χ)
    (bound : PairSpace d → ℝ) (hint : Integrable bound (volume.prod volume))
    (hb : ∀ R ≥ 1, ∀ p, ‖both us vs (χ R * f) p‖ ≤ bound p)
    (hl : ∀ p, Tendsto (fun R => both us vs (χ R * f) p) atTop (𝓝 (both us vs f p))) :
    Tendsto (fun R => oscillatory (χ R * f)) atTop (𝓝 (oscillatory (both us vs f))) := by
  have hs (R : ℝ) (hR : R ≥ 1) := both_spec us vs (χ R * f)
    ((hχ.1 R hR).1.mul hf) (hχ.1 R hR).2.mul_right
  suffices Tendsto (fun R => oscillatory (both us vs (χ R * f))) atTop
      (𝓝 (oscillatory (both us vs f))) by
    apply this.congr'
    filter_upwards [eventually_ge_atTop 1] with R hR using (hs R hR).2.2
  unfold oscillatory
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hint ?_
  · filter_upwards [eventually_ge_atTop 1] with R hR
    exact (wave_integrable (hs R hR).1 (hs R hR).2.1).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with R hR
    exact Filter.Eventually.of_forall fun p => by simpa [norm_mul, norm_wave] using hb R hR p
  · exact Filter.Eventually.of_forall fun p => (hl p).const_mul _

def amplitude (a b : Family d) (h : SemiParam) (z : Phase d) (p : PairSpace d) : ℂ :=
  a h (z + p.1) * b h (z + (h.val / 2) • Jt p.2)

lemma amplitude_smooth {a b : Family d} (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (h : SemiParam) (z : Phase d) : ContDiff ℝ ∞ (amplitude a b h z) := by
  unfold amplitude Jt
  apply ContDiff.mul
  · apply (ha.1 h).comp
    fun_prop
  · apply (hb.1 h).comp
    fun_prop

lemma truncated_eq (a b : Family d) (h : SemiParam) (z : Phase d) (χ : PairSpace d → ℂ) :
    truncated (a h) (b h) h z χ =
    ((2 * (Real.pi : ℂ)) ^ (2 * d))⁻¹ * oscillatory (χ * amplitude a b h z) := by
  unfold truncated oscillatory
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [kernel, Pi.mul_apply, wave, amplitude]
  ring

abbrev Amp (d : ℕ) := PairSpace d → ℂ

/-! ## Convergence of all derivatives at each point -/

structure Jets (F : ℝ → Amp d) (f : Amp d) : Prop where
  smooth : ∀ R ≥ 1, ContDiff ℝ ∞ (F R)
  limit : ContDiff ℝ ∞ f
  conv : ∀ k : ℕ, ∀ p, Tendsto (fun R => iteratedFDeriv ℝ k (F R) p)
    atTop (𝓝 (iteratedFDeriv ℝ k f p))

namespace Jets
variable {F G : ℝ → Amp d} {f g : Amp d}

lemma diff_iff (hF : ∀ R ≥ 1, ContDiff ℝ ∞ (F R)) (hf : ContDiff ℝ ∞ f) :
    Jets F f ↔ ∀ k : ℕ, ∀ p, Tendsto
      (fun R => ‖iteratedFDeriv ℝ k (F R - f) p‖) atTop (𝓝 0) := by
  have he (k : ℕ) (p : PairSpace d) :
      (fun R => ‖iteratedFDeriv ℝ k (F R - f) p‖) =ᶠ[atTop]
      (fun R => dist (iteratedFDeriv ℝ k (F R) p) (iteratedFDeriv ℝ k f p)) := by
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [iteratedFDeriv_sub ((hF R hR).of_le (by simp)) (hf.of_le (by simp)),
      Pi.sub_apply, dist_eq_norm]
  exact ⟨fun h k p => (tendsto_iff_dist_tendsto_zero.mp (h.conv k p)).congr' (he k p).symm,
    fun h => ⟨hF, hf, fun k p => tendsto_iff_dist_tendsto_zero.mpr ((h k p).congr' (he k p))⟩⟩

lemma err (h : Jets F f) : ∀ k : ℕ, ∀ p, Tendsto (fun R => ‖iteratedFDeriv ℝ k (F R - f) p‖) atTop (𝓝 0) := (diff_iff h.smooth h.limit).mp h

lemma sub (h : Jets F f) (l : Jets G g) : Jets (fun R => F R - G R) (f - g) := by
  refine ⟨fun R hR => (h.smooth R hR).sub (l.smooth R hR), h.limit.sub l.limit, ?_⟩
  intro k p
  rw [iteratedFDeriv_sub (h.limit.of_le (by simp)) (l.limit.of_le (by simp)), Pi.sub_apply]
  apply ((h.conv k p).sub (l.conv k p)).congr'
  filter_upwards [eventually_ge_atTop 1] with R hR
  rw [iteratedFDeriv_sub ((h.smooth R hR).of_le (by simp)) ((l.smooth R hR).of_le (by simp))]
  rfl

lemma deriv (h : Jets F f) (u : Phase d) : Jets (fun R => dv u (F R)) (dv u f) := by
  apply (diff_iff (fun R hR => dv_smooth (h.smooth R hR) u) (dv_smooth h.limit u)).mpr
  intro k p
  have ht := (h.err (k+1) p).const_mul ‖(u, (0 : Phase d))‖
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop 1] with R hR
  have e : dv u (F R) - dv u f = dv u (F R - f) := by
    funext x
    simp only [dv, Pi.sub_apply, fderiv_sub ((h.smooth R hR).differentiable (by simp) x)
      (h.limit.differentiable (by simp) x), sub_apply]
  rw [e, ← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const
    ((((h.smooth R hR).sub h.limit).fderiv_right (m := ∞) (by simp)).contDiffAt) (by simp)

lemma swap (h : Jets F f) : Jets (fun R => F R ∘ Prod.swap) (f ∘ Prod.swap) := by
  apply (diff_iff (fun R hR => swap_smooth (h.smooth R hR)) (swap_smooth h.limit)).mpr
  intro k p
  apply (h.err k p.swap).congr'
  exact Eventually.of_forall fun R =>
    ((LinearIsometryEquiv.prodComm ℝ (Phase d) (Phase d)).norm_iteratedFDeriv_comp_right
      (F R - f) p k).symm

lemma mul_fixed (h : Jets F f) (hg : ContDiff ℝ ∞ g) :
    Jets (fun R => g * F R) (g * f) := by
  apply (diff_iff (fun R hR => hg.mul (h.smooth R hR)) (hg.mul h.limit)).mpr
  intro k p
  have ht := tendsto_finsetSum (Finset.range (k+1)) fun i _ =>
    (h.err (k-i) p).const_mul ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g p‖)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop 1] with R hR
  change ‖iteratedFDeriv ℝ k (g * F R - g * f) p‖ ≤ _
  rw [← mul_sub]
  exact norm_iteratedFDeriv_mul_le hg ((h.smooth R hR).sub h.limit) p (by simp)

lemma reg (h : Jets F f) (u : Phase d) :
    Jets (fun R => regularize u (F R)) (regularize u f) :=
  (h.sub ((h.deriv u).deriv u)).mul_fixed ((weight_smooth u).comp contDiff_snd)

lemma iter (h : Jets F f) (us : List (Phase d)) :
    Jets (fun R => passes us (F R)) (passes us f) := by
  induction us generalizing F f with
  | nil => exact h
  | cons u us ih => exact ih (h.reg u)

lemma pointwise (h : Jets F f) (p : PairSpace d) :
    Tendsto (fun R => F R p) atTop (𝓝 (f p)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply, dist_eq_norm] using h.err 0 p

end Jets

lemma both_tendsto (us vs : List (Phase d)) (f : Amp d) (hf : ContDiff ℝ ∞ f)
    (χ : ℝ → Amp d) (hχ : IsCutoff χ) (p : PairSpace d) :
    Tendsto (fun R => both us vs (χ R * f) p) atTop (𝓝 (both us vs f p)) := by
  have hj : Jets χ 1 := ⟨fun R hR => (hχ.1 R hR).1, contDiff_const, hχ.2.2⟩
  have hm : Jets (fun R => χ R * f) f := by
    simpa only [one_mul, mul_one, mul_comm f] using hj.mul_fixed hf
  exact (((hm.swap.iter us).swap.iter vs).pointwise p)

def RegularizedBound (us vs : List (Phase d)) (f : Amp d) : Prop :=
  ∀ χ : ℝ → Amp d, IsCutoff χ → ∃ B : PairSpace d → ℝ,
    Integrable B (volume.prod volume) ∧ ∀ R ≥ 1, ∀ p, ‖both us vs (χ R * f) p‖ ≤ B p

theorem product_of_bound (us vs : List (Phase d)) {a b : Family d}
    (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    (hB : ∀ h z, RegularizedBound us vs (amplitude a b h z)) :
    HasProduct a b (fun h z => ((2 * (Real.pi : ℂ)) ^ (2 * d))⁻¹ *
      oscillatory (both us vs (amplitude a b h z))) := by
  intro χ hχ h z
  obtain ⟨B, hi, he⟩ := hB h z χ hχ
  have hs := amplitude_smooth ha hb h z
  simp_rw [truncated_eq]
  exact (oscillatory_limit us vs _ hs χ hχ B hi he (both_tendsto us vs _ hs χ hχ)).const_mul _

/-! ## Derivative bounds for the rational weights -/

/-- Relative pointwise bounds, with no lower bound required on the weight. -/
def Controlled (f : Amp d) (W : PairSpace d → ℝ) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖iteratedFDeriv ℝ k f p‖ ≤ C * W p

lemma Controlled.mul {f g : Amp d} {U V : PairSpace d → ℝ} {k : ℕ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hU : ∀ i ≤ k, Controlled f U i) (hV : ∀ i ≤ k, Controlled g V i) :
    Controlled (f * g) (U * V) k := by
  unfold Controlled at *
  choose A hA ha using hU
  choose B hB hb using hV
  let c := fun i => (k.choose i : ℝ) * A (min i k) (min_le_right _ _) *
    B (k-i) (Nat.sub_le _ _)
  refine ⟨∑ i ∈ Finset.range (k+1), c i, Finset.sum_nonneg ?_, fun p => ?_⟩
  · intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hA _ _)) (hB _ _)
  apply (norm_iteratedFDeriv_mul_le hf hg p (n := k) (by simp)).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hai := ha (min i k) (min_le_right _ _) p
  conv_lhs at hai => rw [min_eq_left hik]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hai (Nat.cast_nonneg (α := ℝ) (k.choose i)))
    (hb (k-i) (Nat.sub_le _ _) p) (norm_nonneg _) (mul_nonneg (by positivity)
      ((norm_nonneg _).trans hai))).trans
  dsimp [c]
  exact le_of_eq (by ring)

def resolvent (L : PairSpace d →L[ℝ] ℂ) : Amp d := fun p => (1 + L p)⁻¹

lemma resolvent_bounds (L : PairSpace d →L[ℝ] ℂ) (hL : ∀ p, 1 ≤ ‖1 + L p‖) :
    ContDiff ℝ ∞ (resolvent L) ∧
    ∀ k, Controlled (resolvent L) (fun p => ‖resolvent L p‖) k := by
  have hn (p) : 1 + L p ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hL p))
  have hf : ContDiff ℝ ∞ (resolvent L) := (contDiff_const.add L.contDiff).inv hn
  let M : ℂ →L[ℝ] (PairSpace d →L[ℝ] ℂ) :=
    (ContinuousLinearMap.toSpanSingleton ℂ (-L)).restrictScalars ℝ
  have he : fderiv ℝ (resolvent L) = M ∘ (resolvent L * resolvent L) := by
    funext p
    have h := (hasDerivAt_inv (hn p)).comp_hasFDerivAt p ((L.hasFDerivAt).const_add 1)
    change fderiv ℝ ((fun z : ℂ => z⁻¹) ∘ fun x => 1 + L x) p = _
    rw [h.fderiv]
    change _ = (resolvent L p * resolvent L p) • (-L)
    apply ContinuousLinearMap.ext
    intro q
    simp [resolvent, pow_two]
  refine ⟨hf, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨1, zero_le_one, fun p => by simp [norm_iteratedFDeriv_zero]⟩
    | succ n =>
      obtain ⟨C, hC, hb⟩ := Controlled.mul hf hf (k := n)
        (fun i hi => ih i (Nat.lt_succ_of_le hi)) (fun i hi => ih i (Nat.lt_succ_of_le hi))
      refine ⟨‖M‖ * C, by positivity, fun p => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, he, mul_assoc]
      apply (M.norm_iteratedFDeriv_comp_left (hf.mul hf).contDiffAt (by simp)).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (hb p).trans
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        change ‖(1 + L p)⁻¹‖ ≤ 1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hL p))

lemma weight_bounds (u : Phase d) (k : ℕ) :
    Controlled (fun p : PairSpace d => weight u p.2) (fun p => ‖weight u p.2‖) k := by
  let P : Phase d →L[ℝ] ℝ :=
    (innerSL ℝ u.1).comp (ContinuousLinearMap.fst ℝ _ _) +
    (innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ _ _)
  let L : PairSpace d →L[ℝ] ℂ := Complex.I •
    (Complex.ofRealCLM.comp (P.comp (ContinuousLinearMap.snd ℝ _ _)))
  have he (p : PairSpace d) : L p = Complex.I * (phaseDot u p.2 : ℂ) := rfl
  have h₁ : ∀ p, 1 ≤ ‖1 + L p‖ := fun p => by
    simpa [he] using Complex.re_le_norm (1 + L p)
  have h₂ : ∀ p, 1 ≤ ‖1 + (-L) p‖ := fun p => by
    simpa [he] using Complex.re_le_norm (1 + (-L) p)
  obtain ⟨hs, ha⟩ := resolvent_bounds L h₁
  obtain ⟨ht, hb⟩ := resolvent_bounds (-L) h₂
  have hw : (fun p : PairSpace d => weight u p.2) = resolvent L * resolvent (-L) := by
    funext p
    simp only [weight, Pi.mul_apply, resolvent, neg_apply, he, ← mul_inv]
    congr 1
    linear_combination (phaseDot u p.2 : ℂ)^2 * Complex.I_sq
  have hv : (fun p : PairSpace d => ‖weight u p.2‖) =
      (fun p => ‖resolvent L p‖) * (fun p => ‖resolvent (-L) p‖) := by
    funext p
    simpa only [Pi.mul_apply, norm_mul] using congrArg norm (congrFun hw p)
  rw [hw, hv]
  exact Controlled.mul hs ht (fun i _ => ha i) (fun i _ => hb i)

/-! ## Quantitative estimates for repeated integration by parts -/

def JetBound (f : Amp d) (p : PairSpace d) (k : ℕ) (M : ℝ) : Prop :=
  ∀ j ≤ k, ‖iteratedFDeriv ℝ j f p‖ ≤ M

namespace JetBound
variable {f g : Amp d} {p : PairSpace d} {k : ℕ} {A B : ℝ}

lemma nonneg (h : JetBound f p k A) : 0 ≤ A :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _))

lemma mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : JetBound f p k A) (hb : JetBound g p k B) : JetBound (f * g) p k (2^k * A * B) := by
  intro j hj
  apply (norm_iteratedFDeriv_mul_le hf hg p (n := j) (by simp)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i hi') (by positivity))
        (hb _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _)
        (mul_nonneg (by positivity) ha.nonneg)
    _ = 2^j * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) ha.nonneg) hb.nonneg

lemma deriv (hf : ContDiff ℝ ∞ f) (ha : JetBound f p (k+1) A) (u : Phase d) :
    JetBound (dv u f) p k (‖(u, (0 : Phase d))‖ * A) := by
  intro j hj
  apply (norm_iteratedFDeriv_clm_apply_const (c := (u, (0 : Phase d))) (n := j)
    ((hf.fderiv_right (m := ∞) (by simp)).contDiffAt (x := p)) (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (ha _ (Nat.succ_le_succ hj)) (norm_nonneg _)

lemma sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : JetBound f p k A) (hb : JetBound g p k B) :
    JetBound (f-g) p k (A+B) := by
  intro j hj
  rw [iteratedFDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp)), Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (ha _ hj) (hb _ hj))

lemma swap (ha : JetBound f p.swap k A) : JetBound (f ∘ Prod.swap) p k A := by
  intro j hj
  exact ((LinearIsometryEquiv.prodComm ℝ (Phase d) (Phase d)).norm_iteratedFDeriv_comp_right
    f p j).trans_le (ha j hj)

end JetBound

lemma weight_jet (u : Phase d) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : PairSpace d,
    JetBound (fun q => weight u q.2) p k (C * ‖weight u p.2‖) := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun p j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj, norm_iteratedFDeriv_zero, one_mul]
  | succ k ih =>
    obtain ⟨C, hC, he⟩ := ih
    obtain ⟨D, hD, hd⟩ := weight_bounds u (k+1)
    refine ⟨max C D, le_max_of_le_left hC, fun p j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · exact (hd p).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    · exact (he p j (Nat.le_of_lt_succ hlt)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

lemma regularize_jet (u : Phase d) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Amp d) (p : PairSpace d) (A : ℝ), ContDiff ℝ ∞ f → JetBound f p (k+2) A →
      JetBound (regularize u f) p k (C * ‖weight u p.2‖ * A) := by
  obtain ⟨C, hC, he⟩ := weight_jet u k
  refine ⟨2^k * C * (1 + ‖(u, (0 : Phase d))‖^2), by positivity, ?_⟩
  intro f p A hf ha
  have hd := JetBound.deriv (dv_smooth hf u) (JetBound.deriv hf ha u) u
  have ha' : JetBound f p k A := fun j hj => ha j (by omega)
  have hs := JetBound.sub hf (dv_smooth (dv_smooth hf u) u) ha' hd
  have h := JetBound.mul ((weight_smooth u).comp contDiff_snd)
    (hf.sub (dv_smooth (dv_smooth hf u) u)) (he p) hs
  intro j hj
  exact (h j hj).trans_eq (by ring)

def decay : List (Phase d) → Phase d → ℝ
  | [], _ => 1
  | u :: us, w => ‖weight u w‖ * decay us w

lemma passes_jet (us : List (Phase d)) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Amp d) (p : PairSpace d) (A : ℝ), ContDiff ℝ ∞ f →
      JetBound f p (k+2*us.length) A → JetBound (passes us f) p k (C * decay us p.2 * A) := by
  induction us with
  | nil => exact ⟨1, zero_le_one, fun f p A _ h => by simpa [passes, decay] using h⟩
  | cons u us ih =>
    obtain ⟨C, hC, he⟩ := ih
    obtain ⟨D, hD, hd⟩ := regularize_jet u (k + 2 * us.length)
    refine ⟨C * D, mul_nonneg hC hD, fun f p A hf ha j hj => ?_⟩
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc] at ha
    apply (he _ p _ (regularize_smooth hf u) (hd f p A hf ha) j hj).trans_eq
    rw [decay]
    ring

lemma passes_smooth (us : List (Phase d)) {f : Amp d} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (passes us f) := by
  induction us generalizing f with
  | nil => exact hf
  | cons u us ih => exact ih (regularize_smooth hf u)

theorem both_jet (us vs : List (Phase d)) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f : Amp d) (p : PairSpace d) (A : ℝ), ContDiff ℝ ∞ f →
      JetBound f p (k+2*vs.length+2*us.length) A →
      JetBound (both us vs f) p k (C * decay us p.1 * decay vs p.2 * A) := by
  obtain ⟨C, hC, he⟩ := passes_jet us (k+2*vs.length)
  obtain ⟨D, hD, hd⟩ := passes_jet vs k
  refine ⟨C * D, mul_nonneg hC hD, fun f p A hf ha j hj => ?_⟩
  have h := he _ p.swap A (swap_smooth hf) (JetBound.swap (p := p.swap) ha)
  apply (hd _ p _ (swap_smooth (passes_smooth us (swap_smooth hf))) (JetBound.swap h) j hj).trans_eq
  simp only [Prod.snd_swap]
  ring

lemma decay_nonneg (us : List (Phase d)) (p : Phase d) : 0 ≤ decay us p := by
  induction us with
  | nil => exact zero_le_one
  | cons u us ih => exact mul_nonneg (norm_nonneg _) ih

lemma decay_append (us vs : List (Phase d)) (p : Phase d) :
    decay (us ++ vs) p = decay us p * decay vs p := by
  induction us <;> simp [decay, *, mul_assoc]

lemma weight_norm (u p : Phase d) : ‖weight u p‖ = (1 + phaseDot u p ^ 2)⁻¹ := by
  have he : 1 + (phaseDot u p : ℂ)^2 = ((1 + phaseDot u p ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [weight, norm_inv, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma decay_coords (s : Finset (Fin d)) : ∃ us : List (Phase d), ∀ p : Phase d,
    decay us p ≤ (1 + ∑ i ∈ s, ((p.1 i)^2 + (p.2 i)^2))⁻¹ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], fun p => by simp [decay]⟩
  | @insert i s hi ih =>
    obtain ⟨us, hu⟩ := ih
    let e : E d := EuclideanSpace.single i (1 : ℝ)
    refine ⟨(e, 0) :: (0, e) :: us, fun p => ?_⟩
    rw [decay, decay, weight_norm, weight_norm, Finset.sum_insert hi]
    simp only [phaseDot, dot, e, EuclideanSpace.inner_single_left, inner_zero_left,
      map_one, one_mul, zero_add, add_zero]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu p)
      (by positivity)) (by positivity)).trans
    rw [← mul_inv, ← mul_inv]
    apply inv_anti₀ (by positivity)
    let t := ∑ j ∈ s, ((p.1 j)^2 + (p.2 j)^2)
    have ht : 0 ≤ t := by unfold t; positivity
    change 1 + (_ + t) ≤ _ * (_ * (1 + t))
    nlinarith [mul_nonneg (sq_nonneg (p.1 i)) (sq_nonneg (p.2 i)),
      mul_nonneg (sq_nonneg (p.1 i)) ht, mul_nonneg (sq_nonneg (p.2 i)) ht,
      mul_nonneg (mul_nonneg (sq_nonneg (p.1 i)) (sq_nonneg (p.2 i))) ht]

theorem decay_power (d m : ℕ) : ∃ us : List (Phase d), ∀ p : Phase d,
    decay us p ≤ ((1 + ‖p‖^2)⁻¹)^m := by
  obtain ⟨us, hu⟩ := decay_coords (d := d) Finset.univ
  have h (p : Phase d) : decay us p ≤ (1 + ‖p‖^2)⁻¹ := by
    apply (hu p).trans
    apply inv_anti₀ (by positivity)
    rw [Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq,
      ← EuclideanSpace.real_norm_sq_eq, Prod.norm_def]
    rcases le_total ‖p.1‖ ‖p.2‖ with h|h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖p.1‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖p.2‖]
  induction m with
  | zero => exact ⟨[], fun p => by simp [decay]⟩
  | succ m ih =>
    obtain ⟨vs, hv⟩ := ih
    refine ⟨vs ++ us, fun p => ?_⟩
    rw [decay_append, pow_succ]
    exact mul_le_mul (hv p) (h p) (decay_nonneg _ _) (by positivity)

lemma decay_continuous (us : List (Phase d)) : Continuous (decay us) := by
  induction us with
  | nil => exact continuous_const
  | cons u us ih => exact (weight_smooth u).continuous.norm.mul ih

lemma integrable_decay (d : ℕ) : ∃ us : List (Phase d), Integrable (decay us) := by
  let m := finrank ℝ (Phase d) + 1
  obtain ⟨us, hu⟩ := decay_power d m
  let : Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have ht : (finrank ℝ (Phase d) : ℝ) < 2 * (m : ℝ) := by
    unfold m
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ (Phase d))]
  refine ⟨us, (integrable_rpow_neg_one_add_norm_sq ht).mono'
    (decay_continuous us).aestronglyMeasurable ?_⟩
  filter_upwards with p
  rw [Real.norm_eq_abs, abs_of_nonneg (decay_nonneg us p),
    show -(2 * (m : ℝ)) / 2 = -(m : ℝ) by ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
  exact hu p

lemma cutoff_bound {χ : ℝ → Amp d} (hχ : IsCutoff χ) (k : ℕ) :
    ∃ C : ℝ, ∀ R ≥ 1, ∀ p, JetBound (χ R) p k C := by
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := hχ.2.1 0
    exact ⟨C, fun R hR p j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact hC R hR p⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := hχ.2.1 (k+1)
    refine ⟨max C D, fun R hR p j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · exact le_max_of_le_right (hD R hR p)
    · exact le_max_of_le_left (hC R hR p j (Nat.le_of_lt_succ hlt))

lemma bound_of_jets (us : List (Phase d)) (hi : Integrable (decay us))
    {f : Amp d} (hf : ContDiff ℝ ∞ f) (A : ℝ)
    (ha : ∀ p, JetBound f p (0+2*us.length+2*us.length) A) : RegularizedBound us us f := by
  intro χ hχ
  let N := 0+2*us.length+2*us.length
  obtain ⟨C,hC⟩ := cutoff_bound hχ N
  obtain ⟨D,_,hD⟩ := both_jet us us 0
  refine ⟨_, ((hi.mul_prod hi).const_mul D).mul_const (2^N*C*A), ?_⟩
  intro R hR p
  have ht := hD _ p _ ((hχ.1 R hR).1.mul hf)
    (JetBound.mul (hχ.1 R hR).1 hf (hC R hR p) (ha p)) 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at ht
  exact ht.trans_eq (by simp only [N, mul_assoc])

lemma symbol_bound {a : Family d} (ha : IsSemiSymbol a) (k : ℕ) :
    ∃ C, BoundedThrough k a C := by
  induction k with
  | zero =>
    obtain ⟨C,hC⟩ := ha.2 0
    exact ⟨C, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact hC⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ha.2 (k+1)
    refine ⟨max C D, fun j hj h z => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hlt
    · exact le_max_of_le_right (hD h z)
    · exact le_max_of_le_left (hC j (Nat.le_of_lt_succ hlt) h z)

lemma translated_jet (L : PairSpace d →L[ℝ] Phase d) (hL : ‖L‖ ≤ 1)
    {a : Family d} (ha : IsSemiSymbol a) {k : ℕ} {A : ℝ} (hA : BoundedThrough k a A)
    (h : SemiParam) (z : Phase d) (p : PairSpace d) :
    JetBound (fun q => a h (z + L q)) p k A := by
  intro j hj
  have hs : ContDiff ℝ ∞ (fun v => a h (z + v)) :=
    (ha.1 h).comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ j ((fun v => a h (z + v)) ∘ L) p‖ ≤ A
  rw [L.iteratedFDeriv_comp_right hs p (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (by
    simp only [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hL)).trans
  rw [iteratedFDeriv_comp_add_left]
  exact hA j hj h _

def shift (h : SemiParam) : PairSpace d →L[ℝ] Phase d :=
  (h.val / 2) • (((ContinuousLinearMap.snd ℝ (E d) (E d)).prod
    (-ContinuousLinearMap.fst ℝ (E d) (E d))).comp (ContinuousLinearMap.snd ℝ _ _))

lemma shift_norm (h : SemiParam) : ‖shift (d := d) h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖(h.val / 2) • Jt p.2‖ ≤ _
  have hn : ‖Jt p.2‖ = ‖p.2‖ := by simp [Jt, Prod.norm_def, max_comm]
  have h0 := h.property.1
  have h1 := h.property.2
  rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact mul_le_mul (by linarith) (le_max_right _ _) (norm_nonneg _) zero_le_one

lemma amplitude_jet {a b : Family d} (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    {k : ℕ} {A B : ℝ} (hA : BoundedThrough k a A) (hB : BoundedThrough k b B)
    (h : SemiParam) (z : Phase d) (p : PairSpace d) :
    JetBound (amplitude a b h z) p k (2^k*A*B) := by
  let L := ContinuousLinearMap.fst ℝ (Phase d) (Phase d)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact le_max_left _ _
  have hl := translated_jet L hL ha hA h z p
  have hr := translated_jet (shift h) (shift_norm h) hb hB h z p
  exact JetBound.mul ((ha.1 h).comp (contDiff_const.add L.contDiff))
    ((hb.1 h).comp (contDiff_const.add (shift h).contDiff)) hl hr

theorem regularized_product (us : List (Phase d)) (hi : Integrable (decay us))
    {a b : Family d} (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) :
    HasProduct a b (fun h z => ((2 * (Real.pi : ℂ)) ^ (2 * d))⁻¹ *
      oscillatory (both us us (amplitude a b h z))) := by
  let N := 0+2*us.length+2*us.length
  obtain ⟨A,hA⟩ := symbol_bound ha N
  obtain ⟨B,hB⟩ := symbol_bound hb N
  exact product_of_bound us us ha hb fun h z =>
    bound_of_jets us hi (amplitude_smooth ha hb h z) (2^N*A*B) (amplitude_jet ha hb hA hB h z)

theorem cutoff_independent {a b : Family d} (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) :
    HasProduct a b (product a b) := by
  obtain ⟨us, hi⟩ := integrable_decay d
  have ht := regularized_product us hi ha hb
  rw [← ht.eq_product]
  exact ht

theorem product_bound_zero (d : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ a b : Family d, IsSemiSymbol a → IsSemiSymbol b →
      ∀ A B : ℝ, BoundedThrough N a A → BoundedThrough N b B →
      ∀ h z, ‖product a b h z‖ ≤ C * A * B := by
  obtain ⟨us,hi⟩ := integrable_decay d
  obtain ⟨D,hD,hd⟩ := both_jet us us 0
  let N := 0 + 2 * us.length + 2 * us.length
  let c := ((2 * (Real.pi : ℂ)) ^ (2 * d))⁻¹
  let g := fun p : PairSpace d => decay us p.1 * decay us p.2
  have hg : Integrable g (volume.prod volume) := hi.mul_prod hi
  have hpos : 0 ≤ ∫ p, g p ∂volume.prod volume :=
    integral_nonneg fun p => mul_nonneg (decay_nonneg _ _) (decay_nonneg _ _)
  refine ⟨N, ‖c‖ * D * (∫ p, g p ∂volume.prod volume) * 2^N, by positivity, ?_⟩
  intro a b ha hb A B hA hB h z
  rw [← (regularized_product us hi ha hb).eq_product, norm_mul]
  have hbnd : ‖oscillatory (both us us (amplitude a b h z))‖ ≤
      ∫ p, D * g p * (2^N * A * B) ∂volume.prod volume := by
    apply norm_integral_le_of_norm_le ((hg.const_mul D).mul_const _)
    filter_upwards with p
    have ht := hd _ p _ (amplitude_smooth ha hb h z) (amplitude_jet ha hb hA hB h z p) 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at ht
    rw [norm_mul, norm_wave, one_mul]
    exact ht.trans_eq (by simp [g, mul_assoc])
  rw [integral_mul_const, integral_const_mul] at hbnd
  exact (mul_le_mul_of_nonneg_left hbnd (norm_nonneg c)).trans_eq (by ring)

/-- Extra integrations by parts compensate for arbitrary polynomial growth in w. -/
theorem integrable_decay_growth (d J : ℕ) :
    ∃ vs : List (Phase d), Integrable (fun w => decay vs w * (1 + ‖w‖)^J) := by
  obtain ⟨us, hi⟩ := integrable_decay d
  obtain ⟨vs, hv⟩ := decay_power d J
  refine ⟨us ++ vs, (hi.mul_const ((2 : ℝ)^J)).mono' ?_ ?_⟩
  · exact ((decay_continuous _).mul ((continuous_const.add continuous_norm).pow J)).aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (decay_nonneg _ _) (by positivity)),
    decay_append, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (decay_nonneg _ _)
  apply (mul_le_mul_of_nonneg_right (hv w) (by positivity : 0 ≤ (1 + ‖w‖)^J)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖w‖ - 1)]

theorem polynomial_majorant (d J k : ℕ) :
    ∃ (us vs : List (Phase d)) (N : ℕ) (B : PairSpace d → ℝ),
      Integrable B (volume.prod volume) ∧
      ∀ (f : Amp d) (A : ℝ), ContDiff ℝ ∞ f →
      (∀ p, JetBound f p N (A * (1 + ‖p.2‖)^J)) →
      ∀ p, JetBound (both us vs f) p k (B p * A) := by
  obtain ⟨us, hu⟩ := integrable_decay d
  obtain ⟨vs, hv⟩ := integrable_decay_growth d J
  obtain ⟨C, _, hC⟩ := both_jet us vs k
  refine ⟨us, vs, k+2*vs.length+2*us.length, _, (hu.mul_prod hv).const_mul C, ?_⟩
  intro f A hf ha p j hj
  exact (hC f p _ hf (ha p) j hj).trans_eq (by ring)

def HasOscillatoryIntegral (f : Amp d) (c : ℂ) : Prop :=
  ∀ χ : ℝ → Amp d, IsCutoff χ →
    Tendsto (fun R => oscillatory (χ R * f)) atTop (𝓝 c)

lemma HasOscillatoryIntegral.unique {f : Amp d} {c c' : ℂ}
    (h : HasOscillatoryIntegral f c) (h' : HasOscillatoryIntegral f c') : c = c' := by
  obtain ⟨χ, hχ⟩ := exists_cutoff d
  exact tendsto_nhds_unique (h χ hχ) (h' χ hχ)

/-- An order-J oscillatory integral needs only finitely many derivatives, even
when the same polynomial growth is allowed for all derivatives used. -/
theorem oscillatory_estimate (d J : ℕ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : Amp d) (A : ℝ), ContDiff ℝ ∞ f →
    (∀ p, JetBound f p N (A * (1 + ‖p.2‖)^J)) →
    ∃ c, HasOscillatoryIntegral f c ∧ ‖c‖ ≤ C * A := by
  obtain ⟨us, vs, N, B, hi, hB⟩ := polynomial_majorant d J 0
  refine ⟨N, |∫ p, B p ∂volume.prod volume|, abs_nonneg _, ?_⟩
  intro f A hf ha
  refine ⟨oscillatory (both us vs f), ?_, ?_⟩
  · intro χ hχ
    obtain ⟨K, hk⟩ := cutoff_bound hχ N
    refine oscillatory_limit us vs _ hf χ hχ _ (hi.mul_const (2^N*K*A)) ?_
      (both_tendsto us vs _ hf χ hχ)
    intro R hR p
    have ht (q : PairSpace d) : JetBound (χ R * f) q N (2^N*K*A * (1+‖q.2‖)^J) := by
      rw [mul_assoc (2^N*K) A]
      exact JetBound.mul (hχ.1 R hR).1 hf (hk R hR q) (ha q)
    simpa only [norm_iteratedFDeriv_zero] using
      hB (χ R * f) _ ((hχ.1 R hR).1.mul hf) ht p 0 le_rfl
  · have hA : 0 ≤ A := by simpa using (ha 0).nonneg
    have hle : ‖oscillatory (both us vs f)‖ ≤ ∫ p, B p * A ∂volume.prod volume := by
      apply norm_integral_le_of_norm_le (hi.mul_const A)
      filter_upwards with p
      rw [norm_mul, norm_wave, one_mul]
      simpa only [norm_iteratedFDeriv_zero] using hB f A hf ha p 0 le_rfl
    rw [integral_mul_const] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hA)

lemma HasOscillatoryIntegral.add {f g : Amp d} {a b : ℂ}
    (ha : HasOscillatoryIntegral f a) (hb : HasOscillatoryIntegral g b)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    HasOscillatoryIntegral (f + g) (a+b) := by
  intro χ hχ
  apply ((ha χ hχ).add (hb χ hχ)).congr'
  filter_upwards [eventually_ge_atTop 1] with R hR
  obtain ⟨hs, hc⟩ := hχ.1 R hR
  unfold oscillatory
  rw [← integral_add (wave_integrable (f := χ R * f) (hs.mul hf) hc.mul_right)
    (wave_integrable (f := χ R * g) (hs.mul hg) hc.mul_right)]
  simp only [Pi.mul_apply, Pi.add_apply, mul_add]

lemma HasOscillatoryIntegral.smul {f : Amp d} {a : ℂ}
    (ha : HasOscillatoryIntegral f a) (c : ℂ) : HasOscillatoryIntegral (c • f) (c*a) := by
  intro χ hχ
  apply ((ha χ hχ).const_mul c).congr'
  filter_upwards with R
  unfold oscillatory
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Translations of smooth amplitudes with bounded derivatives -/

def dir (v : PairSpace d) (f : Amp d) : Amp d := fun p => fderiv ℝ f p v
def tr (z : Phase d) (f : Amp d) : Amp d := fun p => f ((z,z) + p)

structure Regular (f : Amp d) : Prop where
  smooth : ContDiff ℝ ∞ f
  bdd : ∀ k, ∃ A, ∀ p, JetBound f p k A

variable {f g : Amp d}

lemma dir_smooth (hf : ContDiff ℝ ∞ f) (v : PairSpace d) :
    ContDiff ℝ ∞ (dir v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma JetBound.dir_bound (hf : ContDiff ℝ ∞ f) {A : ℝ} {k : ℕ} {p : PairSpace d}
    (ha : JetBound f p (k+1) A) (u : PairSpace d) :
    JetBound (dir u f) p k (‖u‖ * A) := by
  intro j hj
  apply (norm_iteratedFDeriv_clm_apply_const (c := u) (n := j)
    ((hf.fderiv_right (m := ∞) (by simp)).contDiffAt (x := p)) (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (ha _ (Nat.succ_le_succ hj)) (norm_nonneg _)

lemma Regular.direction (h : Regular f) (v : PairSpace d) : Regular (dir v f) := by
  refine ⟨dir_smooth h.smooth v, fun k => ?_⟩
  obtain ⟨A,ha⟩ := h.bdd (k+1)
  exact ⟨_, fun p => (ha p).dir_bound h.smooth v⟩

lemma Regular.sub (h : Regular f) (l : Regular g) : Regular (f-g) := by
  refine ⟨h.smooth.sub l.smooth, fun k => ?_⟩
  obtain ⟨A,ha⟩ := h.bdd k
  obtain ⟨B,hb⟩ := l.bdd k
  exact ⟨_, fun p => JetBound.sub h.smooth l.smooth (ha p) (hb p)⟩

lemma tr_bound {A : ℝ} {k : ℕ} (h : ∀ p, JetBound f p k A) (z : Phase d) (p : PairSpace d) :
    JetBound (tr z f) p k A := by
  intro j hj
  unfold tr
  rw [iteratedFDeriv_comp_add_left]
  exact h _ _ hj

lemma Regular.translate (h : Regular f) (z : Phase d) : Regular (tr z f) := by
  refine ⟨h.smooth.comp (contDiff_const.add contDiff_id), fun k => ?_⟩
  obtain ⟨A,ha⟩ := h.bdd k
  exact ⟨A, tr_bound ha z⟩

lemma dir_comm (hf : ContDiff ℝ ∞ f) (u v : PairSpace d) : dir u (dir v f) = dir v (dir u f) := by
  funext p
  have hs := hf.contDiffAt (x := p) |>.isSymmSndFDerivAt (by simp)
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  unfold dir
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const u)]
  simpa using hs u v

lemma iter_dir (hf : ContDiff ℝ ∞ f) (v : PairSpace d) (n : ℕ) (m : Fin n → PairSpace d) :
    (fun p => iteratedFDeriv ℝ n (dir v f) p m) =
      dir v (fun p => iteratedFDeriv ℝ n f p m) ∧
    ContDiff ℝ ∞ (fun p => iteratedFDeriv ℝ n f p m) := by
  induction n with
  | zero => simpa only [iteratedFDeriv_zero_apply] using And.intro (rfl : dir v f = dir v f) hf
  | succ n ih =>
    obtain ⟨he,hs⟩ := ih (Fin.tail m)
    have eq (g : Amp d) (hg : ContDiff ℝ ∞ g) :
        (fun p => iteratedFDeriv ℝ (n+1) g p m) =
        dir (m 0) (fun p => iteratedFDeriv ℝ n g p (Fin.tail m)) := by
      funext p
      exact (hg.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n) p).iteratedFDeriv_succ_apply_left'
    rw [eq _ (dir_smooth hf v), eq _ hf, he]
    exact ⟨dir_comm hs _ _, dir_smooth hs _⟩

lemma jet_dir (hf : ContDiff ℝ ∞ f) (v p : PairSpace d) (n : ℕ) :
    iteratedFDeriv ℝ n (dir v f) p = fderiv ℝ (iteratedFDeriv ℝ n f) p v := by
  apply ContinuousMultilinearMap.ext
  intro m
  exact (congrFun (iter_dir hf v n m).1 p).trans
    (fderiv_continuousMultilinear_apply_const_apply
      (hf.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n) p) m v)

lemma quad_error {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {A : ℝ}
    (h : ContDiff ℝ ∞ F) (ha : ∀ x, ‖iteratedFDeriv ℝ 2 F x‖ ≤ A) (x y : X) :
    ‖F y - F x - fderiv ℝ F x (y-x)‖ ≤ A * ‖y-x‖ * ‖y-x‖ := by
  have hA := (norm_nonneg _).trans (ha x)
  refine (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun p _ => h.differentiable (by simp) p) ?_ (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall, dist_eq_norm])
  intro p hp
  apply le_trans _ (mul_le_mul_of_nonneg_left (show ‖p-x‖ ≤ ‖y-x‖ by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hp) hA)
  apply (convex_univ : Convex ℝ (Set.univ : Set X)).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q) _ (Set.mem_univ x) (Set.mem_univ p)
  intro q _
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact ha q

lemma tr_error (hf : Regular f) {N : ℕ} {A : ℝ} (ha : ∀ p, JetBound f p (N+2) A)
    (z v : Phase d) (p : PairSpace d) :
    JetBound (tr (z+v) f - tr z f - tr z (dir (v,v) f)) p N (A * ‖v‖ * ‖v‖) := by
  intro j hj
  have h := hf.translate (z+v)
  have h' := hf.translate z
  have ht := (hf.direction (v,v)).translate z
  rw [iteratedFDeriv_sub ((h.sub h').smooth.of_le (by simp)) (ht.smooth.of_le (by simp)),
    iteratedFDeriv_sub (h.smooth.of_le (by simp)) (h'.smooth.of_le (by simp)),
    Pi.sub_apply, Pi.sub_apply]
  unfold tr
  rw [iteratedFDeriv_comp_add_left, iteratedFDeriv_comp_add_left,
    iteratedFDeriv_comp_add_left, jet_dir hf.smooth]
  have hm : ∀ q, ‖iteratedFDeriv ℝ 2 (iteratedFDeriv ℝ j f) q‖ ≤ A := by
    intro q
    rw [show 2 = 1+1 from rfl, ← norm_iteratedFDeriv_fderiv,
      fderiv_iteratedFDeriv, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_one, norm_fderiv_iteratedFDeriv]
    exact ha q _ (by omega)
  have he := quad_error (hf.smooth.iteratedFDeriv_right (by simp)) hm ((z,z) + p)
    ((z+v,z+v) + p)
  rw [add_sub_add_right_eq_sub, show (z+v,z+v) - (z,z) = (v,v) by ext <;> simp,
    Prod.norm_def, max_self] at he
  exact he

/-! ## Smoothness and seminorm bounds under diagonal translation -/

structure Functional (T : Amp d → ℂ) (N : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  sub : ∀ {f g}, Regular f → Regular g → T (f-g) = T f - T g
  smul : ∀ {f}, Regular f → ∀ r : ℝ, T (r • f) = r • T f
  bound : ∀ {f A}, Regular f → (∀ p, JetBound f p N A) → ‖T f‖ ≤ C * A

def orbit (T : Amp d → ℂ) (f : Amp d) : Phase d → ℂ := fun z => T (tr z f)

namespace Functional
variable {T : Amp d → ℂ} {N : ℕ} {C : ℝ}

lemma derivative (ht : Functional T N C) (hf : Regular f) (z : Phase d) :
    DifferentiableAt ℝ (orbit T f) z ∧ ∀ v, fderiv ℝ (orbit T f) z v =
      orbit T (dir (v,v) f) z := by
  let L : Phase d →ₗ[ℝ] ℂ := {
    toFun := fun v => orbit T (dir (v,v) f) z
    map_add' := by
      intro v w
      have he : tr z (dir (v+w,v+w) f) - tr z (dir (w,w) f) = tr z (dir (v,v) f) := by
        funext p
        change fderiv ℝ f _ ((v,v)+(w,w)) - fderiv ℝ f _ (w,w) = _
        rw [map_add, add_sub_cancel_right]
        rfl
      have hl := ht.sub ((hf.direction (v+w,v+w)).translate z) ((hf.direction (w,w)).translate z)
      rw [he] at hl
      exact sub_eq_iff_eq_add.mp hl.symm
    map_smul' := by
      intro r v
      have he : tr z (dir (r • v,r • v) f) = r • tr z (dir (v,v) f) := by
        funext p
        exact map_smul (fderiv ℝ f ((z,z) + p)) r (v,v)
      unfold orbit
      rw [he, ht.smul ((hf.direction (v,v)).translate z)]
      rfl }
  obtain ⟨A, ha⟩ := hf.bdd (N+2)
  have hd : HasFDerivAt (orbit T f) L.toContinuousLinearMap z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hlim : Tendsto (fun v : Phase d => C * (A * ‖v‖)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun v : Phase d => C * (A * ‖v‖)) := by fun_prop
      simpa using hc.tendsto 0
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with v hv
    have h1 := hf.translate (z+v)
    have h2 := hf.translate z
    have h3 := (hf.direction (v,v)).translate z
    have he := ht.bound ((h1.sub h2).sub h3) (tr_error hf ha z v)
    rw [ht.sub (h1.sub h2) h3, ht.sub h1 h2, ← mul_assoc C] at he
    exact he.trans (mul_le_mul_of_nonneg_right hv.le (norm_nonneg _))
  exact ⟨hd.differentiableAt, fun v => by rw [hd.fderiv]; rfl⟩

lemma smooth (ht : Functional T N C) (hf : Regular f) : ContDiff ℝ ∞ (orbit T f) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous (𝕜 := ℝ) fun z => (ht.derivative hf z).1
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun z => (ht.derivative hf z).1, by simp, fun v => ?_⟩
    simp_rw [fun z => (ht.derivative hf z).2 v]
    exact ih (hf.direction _)

lemma estimate (ht : Functional T N C) (hf : Regular f) (k : ℕ) (A : ℝ)
    (ha : ∀ p, JetBound f p (N+k) A) (z : Phase d) :
    ‖iteratedFDeriv ℝ k (orbit T f) z‖ ≤ C * A := by
  induction k generalizing f A with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact ht.bound (hf.translate z) (tr_bound ha z)
  | succ k ih =>
    apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg ht.nonneg (ha 0).nonneg)
    intro m
    let v := m (Fin.last k)
    have he : (fun x => fderiv ℝ (orbit T f) x v) = orbit T (dir (v,v) f) :=
      funext fun x => (ht.derivative hf x).2 v
    rw [iteratedFDeriv_succ_apply_right,
      ← iteratedFDeriv_clm_apply_const_apply
        ((ht.smooth hf).fderiv_right (m := ∞) (by simp)) (by simp)]
    change ‖iteratedFDeriv ℝ k (fun x => fderiv ℝ (orbit T f) x v) z (Fin.init m)‖ ≤ _
    rw [he, Fin.prod_univ_castSucc]
    have h1 := ih (hf.direction (v,v)) _ (fun p => (ha p).dir_bound hf.smooth (v,v))
    apply ((iteratedFDeriv ℝ k (orbit T (dir (v,v) f)) z).le_opNorm (Fin.init m)).trans
    apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ∏ i, ‖Fin.init m i‖)).trans_eq
    simp only [Prod.norm_def, max_self, Fin.init, v]
    ring
end Functional

def oi (f : Amp d) : ℂ := Classical.epsilon (HasOscillatoryIntegral f)

lemma Regular.hasOI (hf : Regular f) : HasOscillatoryIntegral f (oi f) := by
  obtain ⟨N,C,_,he⟩ := oscillatory_estimate d 0
  obtain ⟨A,hA⟩ := hf.bdd N
  obtain ⟨c,hc,_⟩ := he f A hf.smooth (by simpa using hA)
  exact Classical.epsilon_spec ⟨c,hc⟩

lemma HasOscillatoryIntegral.sub {a b : ℂ} (ha : HasOscillatoryIntegral f a)
    (hb : HasOscillatoryIntegral g b) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    HasOscillatoryIntegral (f-g) (a-b) := by
  simpa only [neg_one_smul, neg_one_mul, sub_eq_add_neg] using
    ha.add (hb.smul (-1)) hf (contDiff_const.smul hg)

lemma oi_functional (d : ℕ) : ∃ N C, Functional (oi (d := d)) N C := by
  obtain ⟨N,C,hC,he⟩ := oscillatory_estimate d 0
  refine ⟨N,C,hC, ?_, ?_, ?_⟩
  · intro f g hf hg
    exact (hf.sub hg).hasOI.unique (hf.hasOI.sub hg.hasOI hf.smooth hg.smooth)
  · intro f hf r
    have hh : HasOscillatoryIntegral (r • f) (r • oi f) := by
      simpa [Complex.coe_smul] using hf.hasOI.smul (r : ℂ)
    exact (Classical.epsilon_spec ⟨_,hh⟩ : HasOscillatoryIntegral _ (oi _)).unique hh
  · intro f A hf ha
    obtain ⟨c,hc,hb⟩ := he f A hf.smooth (by simpa using ha)
    rw [hf.hasOI.unique hc]
    exact hb

def shear (t : ℝ) : PairSpace d →L[ℝ] PairSpace d :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((t / 2) •
    (((ContinuousLinearMap.snd ℝ (E d) (E d)).prod (-ContinuousLinearMap.fst ℝ (E d) (E d))).comp
      (ContinuousLinearMap.snd ℝ _ _)))

lemma shear_norm {t : ℝ} (ht : |t| ≤ 2) : ‖shear (d := d) t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖(p.1, (t/2) • Jt p.2)‖ ≤ _
  rw [Prod.norm_def, one_mul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hn : ‖Jt p.2‖ = ‖p.2‖ := by simp [Jt, Prod.norm_def, max_comm]
  rw [hn]
  exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (le_max_right _ _))

lemma pull_bound (hf : ContDiff ℝ ∞ f) {A : ℝ} {k : ℕ} (ha : ∀ p, JetBound f p k A)
    (L : PairSpace d →L[ℝ] PairSpace d) (hl : ‖L‖ ≤ 1) (p : PairSpace d) :
    JetBound (f ∘ L) p k A := by
  intro j hj
  rw [L.iteratedFDeriv_comp_right hf p (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (by
    simp only [Finset.prod_const]; exact pow_le_one₀ (norm_nonneg _) hl)).trans
  exact ha _ _ hj

lemma Regular.pull (hf : Regular f) (L : PairSpace d →L[ℝ] PairSpace d) (hl : ‖L‖ ≤ 1) :
    Regular (f ∘ L) := by
  refine ⟨hf.smooth.comp L.contDiff, fun k => ?_⟩
  obtain ⟨A,ha⟩ := hf.bdd k
  exact ⟨A, pull_bound hf.smooth ha L hl⟩

def normFactor (d : ℕ) : ℂ := ((2 * (Real.pi : ℂ)) ^ (2*d))⁻¹
def action (t : ℝ) (f : Amp d) : ℂ := normFactor d * oi (f ∘ shear t)

theorem action_functional (d : ℕ) : ∃ N C, ∀ t : ℝ, |t| ≤ 2 →
    Functional (action (d := d) t) N C := by
  obtain ⟨N,C,ht⟩ := oi_functional d
  refine ⟨N, ‖normFactor d‖ * C, fun t h => ⟨mul_nonneg (norm_nonneg _) ht.nonneg, ?_, ?_, ?_⟩⟩
  · intro f g hf hg
    unfold action
    rw [← mul_sub]
    exact congrArg (normFactor d * ·) (ht.sub (hf.pull _ (shear_norm h)) (hg.pull _ (shear_norm h)))
  · intro f hf r
    unfold action
    rw [← mul_smul_comm]
    exact congrArg (normFactor d * ·) (ht.smul (hf.pull _ (shear_norm h)) r)
  · intro f A hf ha
    rw [action, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.bound (hf.pull _ (shear_norm h))
      (pull_bound hf.smooth ha _ (shear_norm h))) (norm_nonneg _)

def tensor (a b : Family d) (h : SemiParam) : Amp d := fun p => a h p.1 * b h p.2

variable {a b : Family d}

lemma tensor_smooth (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (h : SemiParam) :
    ContDiff ℝ ∞ (tensor a b h) :=
  ((ha.1 h).comp contDiff_fst).mul ((hb.1 h).comp contDiff_snd)

lemma tensor_jet (ha : IsSemiSymbol a) (hb : IsSemiSymbol b)
    {k : ℕ} {A B : ℝ} (hA : BoundedThrough k a A) (hB : BoundedThrough k b B)
    (h : SemiParam) (p : PairSpace d) : JetBound (tensor a b h) p k (2^k*A*B) := by
  let L := ContinuousLinearMap.fst ℝ (Phase d) (Phase d)
  let R := ContinuousLinearMap.snd ℝ (Phase d) (Phase d)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact le_max_left _ _
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    rw [one_mul]; exact le_max_right _ _
  have hl := translated_jet L hL ha hA h 0 p
  have hr := translated_jet R hR hb hB h 0 p
  simp only [zero_add] at hl hr
  exact JetBound.mul ((ha.1 h).comp L.contDiff) ((hb.1 h).comp R.contDiff) hl hr

lemma tensor_regular (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (h : SemiParam) :
    Regular (tensor a b h) := by
  refine ⟨tensor_smooth ha hb h, fun k => ?_⟩
  obtain ⟨A,hA⟩ := symbol_bound ha k
  obtain ⟨B,hB⟩ := symbol_bound hb k
  exact ⟨_, tensor_jet ha hb hA hB h⟩

lemma semi_small (h : SemiParam) : |h.val| ≤ 2 := by
  rw [abs_of_pos h.property.1]
  exact le_trans h.property.2 (by norm_num)

theorem product_orbit (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) :
    product a b = fun h => orbit (action h.val) (tensor a b h) := by
  symm
  apply HasProduct.eq_product
  intro χ hχ h z
  simp_rw [truncated_eq]
  have hf := ((tensor_regular ha hb h).translate z).pull (shear h.val) (shear_norm (semi_small h))
  exact (hf.hasOI χ hχ).const_mul (normFactor d)

lemma orbit_symbol {T : SemiParam → Amp d → ℂ} {N : ℕ} {C : ℝ}
    (ht : ∀ h, Functional (T h) N C) (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) :
    IsSemiSymbol (fun h => orbit (T h) (tensor a b h)) := by
  refine ⟨fun h => (ht h).smooth (tensor_regular ha hb h), fun k => ?_⟩
  obtain ⟨A,hA⟩ := symbol_bound ha (N+k)
  obtain ⟨B,hB⟩ := symbol_bound hb (N+k)
  exact ⟨_, fun h z => (ht h).estimate (tensor_regular ha hb h) k _ (tensor_jet ha hb hA hB h) z⟩

theorem convergence : Expected.convergence := by
  intro d
  refine ⟨exists_cutoff d, fun a b ha hb => ⟨cutoff_independent ha hb, ?_⟩⟩
  obtain ⟨N,C,ht⟩ := action_functional d
  rw [product_orbit ha hb]
  exact orbit_symbol (T := fun h => action h.val) (fun h => ht _ (semi_small h)) ha hb
variable {f g : Amp d}

/-! ## Removing expanding cutoffs from the differentiated integrals -/

lemma Regular.integral (hf : Regular f) (us : List (Phase d)) (hi : Integrable (decay us)) :
    oi f = oscillatory (both us us f) := by
  obtain ⟨A,ha⟩ := hf.bdd (0+2*us.length+2*us.length)
  apply hf.hasOI.unique
  intro χ hχ
  obtain ⟨B,hB,hb⟩ := bound_of_jets us hi hf.smooth A ha χ hχ
  exact oscillatory_limit us us f hf.smooth χ hχ B hB hb (both_tendsto us us f hf.smooth χ hχ)

lemma Regular.compact_eq (hf : Regular f) (hc : HasCompactSupport f) : oi f = oscillatory f := by
  obtain ⟨us,hi⟩ := integrable_decay d
  exact (hf.integral us hi).trans (both_spec us us f hf.smooth hc).2.2

lemma compact_regular (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Regular f := by
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨C,_,hC⟩ := hc.exists_bound_iteratedFDeriv hf k
  exact ⟨C, fun p j hj => hC j hj p⟩

lemma plateau (d : ℕ) : ∃ χ : ℝ → Amp d, IsCutoff χ ∧
    ∀ p, ∀ᶠ R in atTop, χ R =ᶠ[𝓝 p] 1 := by
  let e := @toEuclidean (PairSpace d) _ _ _
  let c : ContDiffBump (e 0) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let b := Complex.ofRealCLM ∘ c ∘ e
  have ho : b =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [c.eventuallyEq_one.comp_tendsto (e.continuous.tendsto 0)] with x hx
    change c (e x) = 1 at hx
    simp [b,hx]
  refine ⟨_, scaled_cutoff b (Complex.ofRealCLM.contDiff.comp (c.contDiff.comp e.contDiff))
    ((c.hasCompactSupport.comp_homeomorph e.toHomeomorph).comp_left rfl) ho, fun p => ?_⟩
  have ht : Tendsto (fun R : ℝ => R⁻¹ • p) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.smul_const p : Tendsto
      (fun R : ℝ => R⁻¹ • p) atTop (𝓝 ((0 : ℝ) • p)))
  filter_upwards [ht.eventually ho.eventuallyEq_nhds] with R hR
  exact hR.comp_tendsto ((continuous_id.const_smul R⁻¹).tendsto p)

lemma oi_local_zero {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] (F : ι → Amp d)
    (hr : ∀ᶠ i in l, Regular (F i))
    (hb : ∀ k, ∃ A, ∀ᶠ i in l, ∀ p, JetBound (F i) p k A)
    (he : ∀ p, ∀ᶠ i in l, F i =ᶠ[𝓝 p] 0) :
    Tendsto (fun i => oi (F i)) l (𝓝 0) := by
  obtain ⟨us,hi⟩ := integrable_decay d
  obtain ⟨C,_,hc⟩ := both_jet us us 0
  obtain ⟨A,ha⟩ := hb (0+2*us.length+2*us.length)
  have ht : Tendsto (fun i => oscillatory (both us us (F i))) l
      (𝓝 (∫ _ : PairSpace d, (0:ℂ) ∂volume.prod volume)) := by
    unfold oscillatory
    refine tendsto_integral_filter_of_dominated_convergence _
      ?_ ?_ (((hi.mul_prod hi).const_mul C).mul_const A) ?_
    · filter_upwards [hr] with i h
      exact (wave_smooth.continuous.mul (passes_smooth us
        (swap_smooth (passes_smooth us (swap_smooth h.smooth)))).continuous).aestronglyMeasurable
    · filter_upwards [hr,ha] with i h hA
      filter_upwards with p
      have ht := hc _ p _ h.smooth (hA p) 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at ht
      rw [norm_mul, norm_wave, one_mul]
      exact ht.trans_eq (by simp only [mul_assoc])
    · filter_upwards with p
      apply tendsto_const_nhds.congr'
      filter_upwards [he p,hr] with i h hreg
      have hz : ∀ k : ℕ, ‖iteratedFDeriv ℝ k (F i) p‖ ≤ 0 := by
        intro k
        rw [(h.iteratedFDeriv ℝ k).eq_of_nhds]
        simp
      -- both_jet holds pointwise at p.
      have ht := hc _ p 0 hreg.smooth (fun j _ => hz j) 0 le_rfl
      rw [norm_iteratedFDeriv_zero, mul_zero] at ht
      rw [norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)), mul_zero]
  rw [integral_zero] at ht
  exact ht.congr' (hr.mono fun i h => (h.integral us hi).symm)

lemma dv_pull (hf : Regular f) (t : ℝ) (u : Phase d) :
    dv u (f ∘ shear t) = dir (u,0) f ∘ shear t := by
  funext p
  unfold dv dir
  rw [fderiv_comp p (hf.smooth.differentiable (by simp) _) ((shear t).differentiable _),
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply]
  have he : shear t (u,0) = (u,0) := by
    change (u, (t/2) • Jt 0) = _
    simp [Jt]
  rw [he]

def term (u : Phase d) (χ f : Amp d) (t : ℝ) := oscillatory (dv u (χ * (f ∘ shear t)))

lemma term_limit {χ : ℝ → Amp d} (hχ : IsCutoff χ)
    (ho : ∀ p, ∀ᶠ R in atTop, χ R =ᶠ[𝓝 p] 1)
    (hf : Regular f) (u : Phase d) (t : ℝ) (ht : |t| < 2) :
    Tendsto (fun q : ℝ × ℝ => term u (χ q.1) f q.2 - oi (dir (u,0) f ∘ shear q.2))
      (atTop ×ˢ 𝓝 t) (𝓝 0) := by
  let G := fun q : ℝ × ℝ => f ∘ shear q.2
  let F := fun q : ℝ × ℝ => dv u (χ q.1 * G q) - dv u (G q)
  have good : ∀ᶠ q : ℝ × ℝ in atTop ×ˢ 𝓝 t, 1 ≤ q.1 ∧ |q.2| ≤ 2 :=
    (tendsto_fst.eventually (eventually_ge_atTop 1)).and
      (tendsto_snd.eventually ((continuous_abs.tendsto t).eventually (ge_mem_nhds ht)))
  have hr (q : ℝ × ℝ) (hq : 1 ≤ q.1 ∧ |q.2| ≤ 2) :
      Regular (G q) ∧ Regular (dv u (χ q.1 * G q)) ∧ HasCompactSupport (dv u (χ q.1 * G q)) := by
    have hg := hf.pull _ (shear_norm hq.2)
    obtain ⟨hs,hc⟩ := hχ.1 q.1 hq.1
    have hc' : HasCompactSupport (χ q.1 * G q) := hc.mul_right
    exact ⟨hg, compact_regular (dv_smooth (hs.mul hg.smooth) u) (dv_compact hc' u), dv_compact hc' u⟩
  suffices Tendsto (fun q => oi (F q)) (atTop ×ˢ 𝓝 t) (𝓝 0) by
    apply this.congr'
    filter_upwards [good] with q hq
    obtain ⟨h1,h2,h3⟩ := hr q hq
    obtain ⟨N,C,hT⟩ := oi_functional d
    unfold F term
    rw [hT.sub (g := dv u (G q)) h2 (h1.direction (u,0)), h2.compact_eq h3, ← dv_pull hf]
  apply oi_local_zero
  · filter_upwards [good] with q hq
    obtain ⟨h1,h2,_⟩ := hr q hq
    exact h2.sub (h1.direction (u,0))
  · intro k
    obtain ⟨K,hK⟩ := cutoff_bound hχ (k+1)
    obtain ⟨A,hA⟩ := hf.bdd (k+1)
    refine ⟨‖(u,(0 : Phase d))‖ * (2^(k+1)*K*A) + ‖(u,(0 : Phase d))‖ * A, ?_⟩
    filter_upwards [good] with q hq
    intro p
    obtain ⟨h1,h2,_⟩ := hr q hq
    have hg := pull_bound hf.smooth hA _ (shear_norm hq.2) p
    have hs := (hχ.1 q.1 hq.1).1
    exact JetBound.sub h2.smooth (dv_smooth h1.smooth u)
      (JetBound.deriv (hs.mul h1.smooth) (JetBound.mul hs h1.smooth (hK _ hq.1 p) hg) u)
      (JetBound.deriv h1.smooth hg u)
  · intro p
    filter_upwards [tendsto_fst.eventually (ho p)] with q hq
    have he : χ q.1 * G q =ᶠ[𝓝 p] G q := by
      simpa using hq.mul (EventuallyEq.rfl (f := G q))
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    change fderiv ℝ (χ q.1 * G q) y (u,0) - fderiv ℝ (G q) y (u,0) = 0
    rw [hy, sub_self]

/-! ## The mixed differential operator and displacement derivative -/

def xaxis (i : Fin d) : Phase d := (EuclideanSpace.single i 1, 0)
def paxis (i : Fin d) : Phase d := (0, EuclideanSpace.single i 1)

def mixed (u v : Phase d) (f : Amp d) := dir (u,0) (dir (0,v) f)
def bracket (i : Fin d) (f : Amp d) :=
  mixed (paxis i) (xaxis i) f - mixed (xaxis i) (paxis i) f
def lam (f : Amp d) := ∑ i : Fin d, bracket i f

lemma axis_sum (w : Phase d) :
    (∑ i : Fin d, ((phaseDot (paxis i) w) • ((0,xaxis i) : PairSpace d) -
      (phaseDot (xaxis i) w) • ((0,paxis i) : PairSpace d))) = (0, Jt w) := by
  ext <;> simp [phaseDot, dot, paxis, xaxis, Jt, EuclideanSpace.inner_single_left,
    Pi.single_apply, mul_ite, Prod.fst_sum, Prod.snd_sum]

lemma Regular.mixed_reg (hf : Regular f) (u v : Phase d) : Regular (mixed u v f) :=
  (hf.direction _).direction _

lemma Regular.bracket_reg (hf : Regular f) (i : Fin d) : Regular (bracket i f) :=
  (hf.mixed_reg _ _).sub (hf.mixed_reg _ _)

lemma Regular.zero : Regular (0 : Amp d) :=
  compact_regular contDiff_const (HasCompactSupport.intro isCompact_empty (by intros; rfl))

lemma Regular.add (hf : Regular f) (hg : Regular g) : Regular (f + g) := by
  simpa using hf.sub (Regular.zero.sub hg)

lemma regular_sum {ι : Type} (s : Finset ι) (F : ι → Amp d) (hh : ∀ i, Regular (F i)) :
    Regular (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.zero (d := d))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hh a).add ih

lemma Regular.lam_reg (hf : Regular f) : Regular (lam f) :=
  regular_sum _ _ hf.bracket_reg

lemma Functional.sum {T : Amp d → ℂ} {N C} (ht : Functional T N C)
    {ι : Type} (s : Finset ι) (F : ι → Amp d) (hh : ∀ i, Regular (F i)) :
    T (∑ i ∈ s, F i) = ∑ i ∈ s, T (F i) := by
  classical
  have h0 : T 0 = 0 := by simpa using ht.sub Regular.zero Regular.zero
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs := regular_sum s F hh
    have he := ht.sub ((hh a).add hs) hs
    rw [add_sub_cancel_right, ih] at he
    exact sub_eq_iff_eq_add.mp he.symm

lemma lam_bound (hf : Regular f) {A : ℝ} {k : ℕ} (p : PairSpace d)
    (ha : JetBound f p (k+2) A) :
    JetBound (lam f) p k ((d : ℝ) * (A+A)) := by
  have hm (u v : Phase d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      JetBound (mixed u v f) p k A := by
    have he := (ha.dir_bound hf.smooth (0,v)).dir_bound (dir_smooth hf.smooth _) (u,0)
    simpa only [mixed, Prod.norm_def, norm_zero, hu, hv, max_eq_left zero_le_one,
      max_eq_right zero_le_one, one_mul] using he
  have hb (i : Fin d) : JetBound (bracket i f) p k (A+A) := by
    have hx : ‖xaxis i‖ = 1 := by simp [xaxis, Prod.norm_def]
    have hy : ‖paxis i‖ = 1 := by simp [paxis, Prod.norm_def]
    exact JetBound.sub (hf.mixed_reg _ _).smooth (hf.mixed_reg _ _).smooth
      (hm _ _ hy hx) (hm _ _ hx hy)
  intro j hj
  unfold lam
  rw [iteratedFDeriv_sum_apply (fun i _ => ((hf.bracket_reg i).smooth.of_le (by simp)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i j hj)

def slope (p : PairSpace d) : PairSpace d := (2:ℝ)⁻¹ • ((0,Jt p.2) : PairSpace d)

lemma shear_derivative (p : PairSpace d) (t : ℝ) :
    HasDerivAt (fun s => shear s p) (slope p) t := by
  have he : (fun s => shear s p) =
      fun s : ℝ => ((p.1,0) : PairSpace d) + s • slope p := by
    funext s
    change (p.1, (s/2) • Jt p.2) = _
    simp [slope, smul_smul, div_eq_mul_inv]
  rw [he]
  simpa using ((hasDerivAt_id' t).smul_const (slope p)).const_add ((p.1,0) : PairSpace d)

def integrand (χ f : Amp d) (t : ℝ) (p : PairSpace d) :=
  wave p * (χ p * f (shear t p))

def tangent (χ f : Amp d) (t : ℝ) (p : PairSpace d) :=
  wave p * (χ p * fderiv ℝ f (shear t p) (slope p))

lemma compact_derivative {χ : Amp d} (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hf : Regular f) (t : ℝ) :
    HasDerivAt (fun s => oscillatory (χ * (f ∘ shear s)))
      (∫ p, tangent χ f t p ∂volume.prod volume) t := by
  obtain ⟨A, ha⟩ := hf.bdd 1
  have hb (p : PairSpace d) : ‖fderiv ℝ f p‖ ≤ A := by
    simpa only [norm_iteratedFDeriv_one] using ha p 1 le_rfl
  have hsl : Continuous (slope (d := d)) := by unfold slope Jt; fun_prop
  have hdi : Continuous (tangent χ f t) :=
    wave_smooth.continuous.mul (hs.continuous.mul
      (((hf.smooth.continuous_fderiv (by simp)).comp (shear t).continuous).clm_apply hsl))
  have hi (s : ℝ) : Integrable (integrand χ f s) (volume.prod volume) :=
    wave_integrable (hs.mul (hf.smooth.comp (shear s).contDiff)) hc.mul_right
  have hbi : Integrable (fun p => ‖χ p‖ * (A * ‖slope p‖)) (volume.prod volume) :=
    (hs.continuous.norm.mul (continuous_const.mul hsl.norm)).integrable_of_hasCompactSupport
      hc.norm.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := integrand χ f)
    (F' := tangent χ f) (s := Set.univ) (Filter.univ_mem)
    (Eventually.of_forall fun s => (hi s).aestronglyMeasurable) (hi t)
    hdi.aestronglyMeasurable ?_ hbi ?_).2
  · filter_upwards with p
    intro s _
    unfold tangent
    rw [norm_mul, norm_wave, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ f (shear s p)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) (norm_nonneg _)
  · filter_upwards with p
    intro s _
    have h := (hf.smooth.differentiable (by simp) (shear s p)).hasFDerivAt
    exact ((h.comp_hasDerivAt s (shear_derivative p s)).const_mul (χ p)).const_mul (wave p)

def component (u v : Phase d) (χ f : Amp d) (t : ℝ) (p : PairSpace d) :=
  wave p * ((phaseDot u p.2 : ℂ) * (χ p * dir (0,v) f (shear t p)))

lemma component_spec {χ : Amp d} (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hf : Regular f) (t : ℝ) (u v : Phase d) :
    Integrable (component u v χ f t) (volume.prod volume) ∧
      (∫ p, component u v χ f t p ∂volume.prod volume) =
        -Complex.I * term u χ (dir (0,v) f) t := by
  have hg : ContDiff ℝ ∞ (χ * (dir (0,v) f ∘ shear t)) :=
    hs.mul ((dir_smooth hf.smooth _).comp (shear t).contDiff)
  have hl : ContDiff ℝ ∞ (fun p : PairSpace d => (phaseDot u p.2 : ℂ)) := by
    apply Complex.ofRealCLM.contDiff.comp
    change ContDiff ℝ ∞ (fun p : PairSpace d => phaseDot u p.2)
    unfold phaseDot dot
    apply ContDiff.add <;> apply ContDiff.inner <;> fun_prop
  have hgc : HasCompactSupport (χ * (dir (0,v) f ∘ shear t)) := hc.mul_right
  exact ⟨wave_integrable (hl.mul hg) hgc.mul_left, integrate_direction _ hg hgc u⟩

def κ : ℂ := (2 * Complex.I)⁻¹

def cutDeriv (χ f : Amp d) (t : ℝ) : ℂ := κ * ∑ i : Fin d,
  (term (paxis i) χ (dir (0,xaxis i) f) t - term (xaxis i) χ (dir (0,paxis i) f) t)

lemma cut_derivative {χ : Amp d} (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hf : Regular f) (t : ℝ) :
    HasDerivAt (fun s => oscillatory (χ * (f ∘ shear s))) (cutDeriv χ f t) t := by
  have he (p : PairSpace d) : tangent χ f t p = (2:ℂ)⁻¹ * ∑ i : Fin d,
      (component (paxis i) (xaxis i) χ f t p - component (xaxis i) (paxis i) χ f t p) := by
    unfold tangent slope
    rw [← axis_sum, map_smul, map_sum, Complex.real_smul]
    simp only [map_sub, map_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      Finset.mul_sum, mul_sub, component, dir]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h := compact_derivative hs hc hf t
  simp_rw [he] at h
  have hm := component_spec hs hc hf t
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun i p => component (paxis i) (xaxis i) χ f t p - component (xaxis i) (paxis i) χ f t p) (fun i _ =>
    (hm (paxis i) (xaxis i)).1.sub (hm (xaxis i) (paxis i)).1)] at h
  have hk : κ = (2:ℂ)⁻¹ * -Complex.I := by simp [κ, mul_comm]
  unfold cutDeriv
  rw [hk, mul_assoc, Finset.mul_sum]
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (hm _ _).1 (hm _ _).1, (hm _ _).2, (hm _ _).2, mul_sub]

lemma oi_lam (hf : Regular f) (t : ℝ) (ht : |t| ≤ 2) :
    oi (lam f ∘ shear t) = ∑ i : Fin d, (oi (mixed (paxis i) (xaxis i) f ∘ shear t)
      - oi (mixed (xaxis i) (paxis i) f ∘ shear t)) := by
  obtain ⟨N,C,hT⟩ := oi_functional d
  have he : lam f ∘ shear t = ∑ i : Fin d, (bracket i f ∘ shear t) := by
    funext p
    simp [lam, Finset.sum_apply]
  rw [he, hT.sum _ _ (fun i => (hf.bracket_reg i).pull _ (shear_norm ht))]
  exact Finset.sum_congr rfl fun i _ => hT.sub
    ((hf.mixed_reg (paxis i) (xaxis i)).pull _ (shear_norm ht))
    ((hf.mixed_reg (xaxis i) (paxis i)).pull _ (shear_norm ht))

lemma action_derivative (hf : Regular f) (t : ℝ) (ht : |t| < 2) :
    HasDerivAt (fun s => action s f) (κ * action t (lam f)) t := by
  obtain ⟨χ,hχ,ho⟩ := plateau d
  suffices HasDerivAt (fun s => oi (f ∘ shear s)) (κ * oi (lam f ∘ shear t)) t by
    unfold action
    rw [mul_left_comm]
    exact this.const_mul _
  refine hasDerivAt_of_tendstoUniformlyOnFilter
    (f := fun R s => oscillatory (χ R * (f ∘ shear s)))
    (f' := fun R s => cutDeriv (χ R) f s) (g' := fun s => κ * oi (lam f ∘ shear s))
    (l := atTop) ?_ ?_ ?_
  · have hl := tendsto_finsetSum Finset.univ fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
      (term_limit hχ ho (hf.direction (0,xaxis i)) (paxis i) t ht).sub
        (term_limit hχ ho (hf.direction (0,paxis i)) (xaxis i) t ht)
    simp only [sub_zero, Finset.sum_const_zero] at hl
    have hz : Tendsto (fun q : ℝ × ℝ => cutDeriv (χ q.1) f q.2 - κ * oi (lam f ∘ shear q.2))
        (atTop ×ˢ 𝓝 t) (𝓝 0) := by
      have h := hl.const_mul κ
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards [tendsto_snd.eventually ((continuous_abs.tendsto t).eventually (ge_mem_nhds ht))] with q hq
      rw [cutDeriv, oi_lam hf _ hq, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      unfold mixed
      ring
    rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    filter_upwards [hz.eventually (Metric.ball_mem_nhds _ hε)] with q hq
    rw [dist_comm, dist_eq_norm]
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  · filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (1:ℝ))] with q hq
    exact cut_derivative (hχ.1 _ hq).1 (hχ.1 _ hq).2 hf q.2
  · filter_upwards [(continuous_abs.tendsto t).eventually (ge_mem_nhds ht)] with s hs
    exact (hf.pull _ (shear_norm hs)).hasOI χ hχ
variable {f g : Amp d}

/-! ## Fourier inversion at zero displacement -/

def double {X : Type} (b : X → ℂ) (p : X × X) := b p.1 * b p.2

lemma double_support {X : Type} [TopologicalSpace X] [T2Space X] {b : X → ℂ} (h : HasCompactSupport b) :
    HasCompactSupport (double b) := by
  apply HasCompactSupport.intro (h.isCompact.prod h.isCompact)
  intro p hp
  by_cases h₁ : p.1 ∈ tsupport b
  · have h₂ : p.2 ∉ tsupport b := fun h₂ => hp ⟨h₁,h₂⟩
    simp [double, image_eq_zero_of_notMem_tsupport h₂]
  · simp [double, image_eq_zero_of_notMem_tsupport h₁]

lemma double_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : X → ℂ} (h : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (double b) :=
  (h.comp contDiff_fst).mul (h.comp contDiff_snd)

lemma double_one {X : Type} [TopologicalSpace X] [Zero X]
    {b : X → ℂ} (h : b =ᶠ[𝓝 0] fun _ => 1) : double b =ᶠ[𝓝 0] fun _ => 1 := by
  have h1 : Tendsto (@Prod.fst X X) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h2 : Tendsto (@Prod.snd X X) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [h1.eventually h, h2.eventually h] with p hp hq
  exact (congrArg₂ (· * ·) hp hq).trans (one_mul _)

lemma scale_pair (F : Phase d → Phase d → ℂ) (R : ℝ) (hr : 0 < R) :
    (∫ v, ∫ w, F v w) = ∫ v, ∫ w, F (R⁻¹ • v) (R • w) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  simp_rw [fun v => Measure.integral_comp_smul_of_nonneg volume (F (R⁻¹ • v)) R (hR := hr.le)]
  rw [integral_smul, Measure.integral_comp_inv_smul volume (fun v => ∫ w, F v w) R,
    abs_of_pos (pow_pos hr _), inv_smul_smul₀ (pow_ne_zero _ hr.ne')]

lemma double_transform (b : E d → ℂ) (v : Phase d) :
    (∫ w : Phase d, wave (v,w) * double b w) = double (fourier b) v := by
  rw [Measure.volume_eq_prod]
  unfold double fourier euclideanVolume
  rw [← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with w
  unfold wave phaseDot dot
  rw [real_inner_comm v.1 w.1, real_inner_comm v.2 w.2, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

def testCut (b : E d → ℂ) (R : ℝ) (p : PairSpace d) :=
  double (double b) (R⁻¹ • p)

lemma cut_eval {b : E d → ℂ} (hχ : IsCutoff (testCut b)) (R : ℝ) (hr : 1 ≤ R)
    (hf : Regular f) : oscillatory (testCut b R * (f ∘ shear 0)) =
      ∫ v : Phase d, (double b (R⁻¹ • R⁻¹ • v) * f (R⁻¹ • v,0)) * double (fourier b) v := by
  have hpos : 0 < R := by linarith
  obtain ⟨hs,hc⟩ := hχ.1 R hr
  have hi := wave_integrable (f := testCut b R * (f ∘ shear 0))
    (hs.mul (hf.smooth.comp (shear 0).contDiff)) hc.mul_right
  unfold oscillatory
  rw [integral_prod _ hi, scale_pair _ R hpos]
  apply integral_congr_ae
  filter_upwards with v
  rw [← double_transform, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have hw : wave (R⁻¹ • v, R • w) = wave (v,w) := by
    simp [wave, phaseDot, dot, real_inner_smul_left, real_inner_smul_right,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  have he : shear (d := d) 0 (R⁻¹ • v,R • w) = (R⁻¹ • v,0) := by
    change (_, ((0:ℝ)/2) • Jt (R • w)) = _
    simp
  rw [hw, Pi.mul_apply, Function.comp_apply, he]
  unfold testCut
  simp only [double, Prod.smul_fst, Prod.smul_snd, inv_smul_smul₀ hpos.ne']
  ring

lemma transform_mass {b : E d → ℂ} (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b)
    (h0 : b 0 = 1) : Integrable (double (fourier b)) ∧
    normFactor d * (∫ v, double (fourier b) v) = 1 := by
  obtain ⟨⟨g,hg⟩,_,he,_⟩ := FourierScale.schwartz (hc.toSchwartzMap hs)
  have hi : Integrable (fourier b) := by
    change (⇑g : E d → ℂ) = fourier b at hg
    rw [← hg]
    exact g.integrable
  have hz := congrFun he 0
  change inverseFourier (fourier b) 0 = b 0 at hz
  simp [inverseFourier, euclideanVolume, dot, h0] at hz
  rw [Measure.volume_eq_prod]
  refine ⟨hi.mul_prod hi, ?_⟩
  unfold normFactor double
  rw [integral_prod_mul, mul_comm 2 d, pow_mul, ← inv_pow, sq, mul_mul_mul_comm, hz, one_mul]

lemma action_zero (hf : Regular f) : action 0 f = f 0 := by
  let c : ContDiffBump (0 : E d) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let b : E d → ℂ := Complex.ofRealCLM ∘ c
  have hs : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp c.contDiff
  have hc : HasCompactSupport b := c.hasCompactSupport.comp_left rfl
  have ho : b =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [c.eventuallyEq_one] with x hx
    change c x = 1 at hx
    simp [b,hx]
  have hχ : IsCutoff (testCut b) := scaled_cutoff _
    (double_smooth (double_smooth hs)) (double_support (double_support hc))
    (double_one (double_one ho))
  obtain ⟨hi,hm⟩ := transform_mass hs hc ho.eq_of_nhds
  obtain ⟨A,ha⟩ := hf.bdd 0
  obtain ⟨B,hb⟩ := (double_smooth hs).continuous.bounded_above_of_compact_support
    (double_support hc)
  let F := fun (R : ℝ) (v : Phase d) =>
    (double b (R⁻¹ • R⁻¹ • v) * f (R⁻¹ • v,0)) * double (fourier b) v
  have hlim : Tendsto (fun R => ∫ v, F R v) atTop
      (𝓝 (∫ v, f 0 * double (fourier b) v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (hi.norm.const_mul (B * A)) ?_
    · filter_upwards with R
      have ht := hf.smooth.continuous
      have hd := (double_smooth hs).continuous
      have hm : Continuous (fun v : Phase d => double b (R⁻¹ • R⁻¹ • v) * f (R⁻¹ • v,0)) := by
        exact (hd.comp ((continuous_id.const_smul R⁻¹).const_smul R⁻¹)).mul
          (ht.comp ((continuous_id.const_smul R⁻¹).prodMk continuous_const))
      exact hm.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards with R
      filter_upwards with v
      have hA : ‖f (R⁻¹ • v,0)‖ ≤ A := by
        simpa only [norm_iteratedFDeriv_zero] using ha (R⁻¹ • v,0) 0 le_rfl
      unfold F
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hb _) hA (norm_nonneg _)
        ((norm_nonneg _).trans (hb 0))) (norm_nonneg _)
    · filter_upwards with v
      have ht : Tendsto (fun R : ℝ => R⁻¹ • v) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.smul_const v : Tendsto
          (fun R : ℝ => R⁻¹ • v) atTop (𝓝 ((0 : ℝ) • v)))
      have ht' : Tendsto (fun R : ℝ => R⁻¹ • R⁻¹ • v) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.smul ht)
      have ht'' : Tendsto (fun R : ℝ => (R⁻¹ • v, (0 : Phase d))) atTop (𝓝 0) :=
        ht.prodMk_nhds tendsto_const_nhds
      have hl := (((double_smooth hs).continuous.tendsto 0).comp ht').mul
        ((hf.smooth.continuous.tendsto 0).comp ht'')
      rw [(double_one ho).eq_of_nhds, one_mul] at hl
      exact hl.mul_const _
  have hlim' : Tendsto (fun R => ∫ v, F R v) atTop (𝓝 (oi (f ∘ shear 0))) := by
    apply ((hf.pull _ (shear_norm (by norm_num : |(0:ℝ)| ≤ 2))).hasOI _ hχ).congr'
    filter_upwards [eventually_ge_atTop 1] with R hR using cut_eval hχ R hR hf
  rw [action, tendsto_nhds_unique hlim' hlim, integral_const_mul, mul_left_comm, hm, mul_one]

/-! ## Taylor estimates with the two symbols held fixed -/

def poly (J : ℕ) (f : Amp d) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range J, (j.factorial : ℂ)⁻¹ * ((t : ℂ) * κ)^j * (lam^[j] f) 0

def errorTerm (J : ℕ) (f : Amp d) (t : ℝ) := action t f - poly J f t

lemma poly_derivative (J : ℕ) (f : Amp d) (t : ℝ) :
    HasDerivAt (poly (J+1) f) (κ * poly J (lam f) t) t := by
  have he : poly (J+1) f = fun s : ℝ => (∑ j ∈ Finset.range J,
      ((j+1).factorial : ℂ)⁻¹ * ((s : ℂ) * κ)^(j+1) * (lam^[j+1] f) 0) + f 0 := by
    funext s
    simp [poly, Finset.sum_range_succ']
  rw [he, poly, Finset.mul_sum]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id' t).ofReal_comp.mul_const κ).pow (i+1)).const_mul
    (((i+1).factorial : ℂ)⁻¹)
  convert h.mul_const ((lam^[i+1] f) 0) using 1
  rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
  have hn : ((i+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  rw [Complex.ofReal_one, one_mul]
  field_simp

lemma error_derivative (hf : Regular f) (J : ℕ) (t : ℝ) (ht : |t| < 2) :
    HasDerivAt (errorTerm (J+1) f) (κ * errorTerm J (lam f) t) t := by
  unfold errorTerm
  rw [mul_sub]
  exact (action_derivative hf t ht).sub (poly_derivative J f t)

lemma error_zero (hf : Regular f) (J : ℕ) : errorTerm (J+1) f 0 = 0 := by
  simp [errorTerm, action_zero hf, poly, Finset.sum_range_succ']

lemma error_bound (d J : ℕ) : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (f : Amp d) (A : ℝ),
    Regular f → (∀ p, JetBound f p N A) → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ‖errorTerm J f t‖ ≤ C * A * t^J := by
  induction J with
  | zero =>
    obtain ⟨N,C,h⟩ := action_functional d
    refine ⟨N,C,(h 0 (by norm_num)).nonneg, fun f A hf ha t ht ht' => ?_⟩
    simpa [errorTerm,poly] using (h t (by rw [abs_of_nonneg ht]; linarith)).bound hf ha
  | succ J ih =>
    obtain ⟨N,C,hC,h⟩ := ih
    refine ⟨N+2, ‖κ‖ * C * d * 2, by positivity, fun f A hf ha t ht ht' => ?_⟩
    have hA := (ha 0).nonneg
    have hd (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        HasDerivWithinAt (errorTerm (J+1) f) (κ * errorTerm J (lam f) s) (Set.Icc 0 t) s :=
      (error_derivative hf J s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])).hasDerivWithinAt
    have hb (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        ‖κ * errorTerm J (lam f) s‖ ≤ ‖κ‖ * (C * (d * (A+A)) * t^J) := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (h _ _ hf.lam_reg (fun p => lam_bound hf p (ha p)) s hs.1 (hs.2.trans ht')).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 J) (by positivity)
    have he := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd hb (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    rw [error_zero hf, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] at he
    exact he.trans_eq (by ring)

lemma dir_sub (hf : Regular f) (hg : Regular g) (u : PairSpace d) :
    dir u (f-g) = dir u f - dir u g := by
  funext p
  unfold dir
  rw [fderiv_sub (hf.smooth.differentiable (by simp) p) (hg.smooth.differentiable (by simp) p)]
  rfl

lemma dir_scale (hf : Regular f) (u : PairSpace d) (r : ℝ) :
    dir u (r • f) = r • dir u f := by
  funext p
  unfold dir
  rw [fderiv_const_smul (hf.smooth.differentiable (by simp) p)]
  rfl

lemma lam_sub (hf : Regular f) (hg : Regular g) : lam (f-g) = lam f - lam g := by
  have he (u v : Phase d) : mixed u v (f-g) = mixed u v f - mixed u v g := by
    unfold mixed
    rw [dir_sub hf hg, dir_sub (hf.direction _) (hg.direction _)]
  unfold lam
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold bracket
  rw [he, he]
  abel

lemma lam_scale (hf : Regular f) (r : ℝ) : lam (r • f) = r • lam f := by
  have he (u v : Phase d) : mixed u v (r • f) = r • mixed u v f := by
    unfold mixed
    rw [dir_scale hf, dir_scale (hf.direction _)]
  simp only [lam, bracket, he, smul_sub, Finset.smul_sum]

lemma Regular.lam_iter (hf : Regular f) (j : ℕ) : Regular (lam^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.lam_reg

lemma poly_sub (hf : Regular f) (hg : Regular g) (J : ℕ) (t : ℝ) :
    poly J (f-g) t = poly J f t - poly J g t := by
  have he (j : ℕ) : lam^[j] (f-g) = lam^[j] f - lam^[j] g := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih, lam_sub (hf.lam_iter j) (hg.lam_iter j)]
  simp only [poly, he, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma poly_scale (hf : Regular f) (J : ℕ) (t r : ℝ) :
    poly J (r • f) t = r • poly J f t := by
  have he (j : ℕ) : lam^[j] (r • f) = r • lam^[j] f := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih, lam_scale (hf.lam_iter j)]
  simp only [poly, he, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

def rest (J : ℕ) (h : SemiParam) (f : Amp d) : ℂ :=
  errorTerm J f h.val / (h.val : ℂ)^J

lemma rest_functional (d J : ℕ) : ∃ N C, 0 ≤ C ∧ ∀ h : SemiParam,
    Functional (rest (d := d) J h) N C := by
  obtain ⟨N,C,hC,hB⟩ := error_bound d J
  obtain ⟨n,c,ht⟩ := action_functional d
  refine ⟨N,C,hC,fun h => ⟨hC,?_,?_,?_⟩⟩
  · intro f g hf hg
    simp only [rest,errorTerm,(ht _ (semi_small h)).sub hf hg,poly_sub hf hg,sub_div]
    abel
  · intro f hf r
    simp only [rest,errorTerm,(ht _ (semi_small h)).smul hf,poly_scale hf,
      Complex.real_smul]
    ring
  · intro f A hf ha
    have hh := h.property.1
    rw [rest, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
      div_le_iff₀ (pow_pos hh _)]
    exact hB f A hf ha _ hh.le h.property.2

/-! ## Identification with the shared Weyl coefficients -/

lemma dir_tr (v : PairSpace d) (z : Phase d) : dir v (tr z f) = tr z (dir v f) := by
  funext p
  unfold dir tr
  rw [fderiv_comp_add_left]

lemma lam_tr (z : Phase d) : lam (tr z f) = tr z (lam f) := by
  funext p
  simp only [lam, bracket, mixed, dir_tr, Finset.sum_apply, Pi.sub_apply]
  simp [tr, Finset.sum_apply]

lemma mixed_eq (hf : Regular f) (u v z w : Phase d) :
    mixed u v f (z,w) = fderiv ℝ (fun p =>
      fderiv ℝ (fun q => f (p,q)) w v) z u := by
  have he : (fun p => fderiv ℝ (fun q => f (p,q)) w v) =
      fun p => dir (0,v) f (p,w) := by
    funext p
    have hh := (hf.smooth.differentiable (by simp) (p,w)).hasFDerivAt
    have h := hh.comp w (hasFDerivAt_prodMk_right p w)
    rw [show (fun q => f (p,q)) = f ∘ (fun q => (p,q)) from rfl, h.fderiv]
    rfl
  rw [he]
  have hh := ((hf.direction (0,v)).smooth.differentiable (by simp) (z,w)).hasFDerivAt
  have h := (hasFDerivAt_prodMk_left (𝕜 := ℝ) z w)
  have hcomp := (show HasFDerivAt (dir (0,v) f) _ ((fun p => (p,w)) z) from hh).comp z h
  rw [show (fun p => dir (0,v) f (p,w)) = dir (0,v) f ∘ (fun p => (p,w)) from rfl, hcomp.fderiv]
  rfl

lemma lam_eq (hf : Regular f) :
    Function.curry (lam f) = weylLambda (Function.curry f) := by
  funext z w
  change lam f (z,w) = _
  rw [lam, Finset.sum_apply, weylLambda]
  apply Finset.sum_congr rfl
  intro i _
  rw [bracket, Pi.sub_apply, mixed_eq hf, mixed_eq hf]
  rfl

lemma lam_power (hf : Regular f) (j : ℕ) :
    Function.curry (lam^[j] f) = weylLambda^[j] (Function.curry f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      lam_eq (hf.lam_iter j), ih]

lemma lam_power_tr (f : Amp d) (z : Phase d) (j : ℕ) :
    lam^[j] (tr z f) = tr z (lam^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, lam_tr]

variable {a b : Family d}

lemma polynomial_eq (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (J : ℕ)
    (h : SemiParam) (z : Phase d) :
    polynomial J a b h z = poly J (tr z (tensor a b h)) h.val := by
  unfold polynomial poly
  apply Finset.sum_congr rfl
  intro j _
  rw [div_eq_mul_inv, lam_power_tr]
  have he : weylLambdaPower j (a h) (b h) z = lam^[j] (tensor a b h) (z,z) :=
    congrFun (congrFun (lam_power (tensor_regular ha hb h) j).symm z) z
  rw [he]
  unfold tr
  rw [add_zero]
  rfl

lemma remainder_orbit (ha : IsSemiSymbol a) (hb : IsSemiSymbol b) (J : ℕ) :
    remainder J a b = fun h => orbit (rest J h) (tensor a b h) := by
  funext h z
  rw [remainder, polynomial_eq ha hb, product_orbit ha hb]
  rfl

theorem expansion : Expected.expansion := by
  intro d a b ha hb J _
  refine ⟨?_, expansion_eq a b J⟩
  obtain ⟨N,C,_,ht⟩ := rest_functional d J
  rw [remainder_orbit ha hb]
  exact orbit_symbol ht ha hb

theorem estimate : Expected.estimate := by
  intro d J k
  obtain ⟨N,C,hC,ht⟩ := rest_functional d J
  refine ⟨N+k,C * 2^(N+k), by positivity, ?_⟩
  intro a b ha hb A B hA hB h z
  rw [remainder_orbit ha hb]
  apply ((ht h).estimate (tensor_regular ha hb h) k _ (tensor_jet ha hb hA hB h) z).trans_eq
  ring
end JointExpansions.AN19.WeylOscillation
