import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Conformal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Conformal
open Geometry TensorCalculus Transport.Native

lemma scale_volume {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Real.sqrt (scale n t ^ n) = t ^ p n := by
  unfold scale p
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
  congr 1
  ring

theorem density : Specs.IndexGeometry.GEO12.Conformal.density := by
  intro M _ g h v _ hv hc x b
  have e : gram h x b = scale M.dim (v x) • gram g x b := by
    ext i j
    exact hc x (b i) (b j)
  have hs : 0 < scale M.dim (v x) := Real.rpow_pos_of_pos (hv x) _
  unfold volumeDensity
  rw [e, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hs.le _),
    scale_volume (hv x)]

variable {M : Manifold} {x : M} {f : M → ℝ}

lemma chain {φ : ℝ → ℝ} {c : ℝ} (h : HasDerivAt φ c (f x))
    (hf : DiffScalar x f) (v : Tangent M x) :
    d (φ ∘ f) x v = c * d f x v := by
  change mvfderiv M.model (φ ∘ f) x v = _
  rw [mvfderiv_comp_apply x h.differentiableAt.mdifferentiableAt hf,
    mvfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  change d f x v * c = _
  ring

lemma expDeriv (t : ℝ) :
    HasDerivAt (fun r : ℝ => Real.exp (2*r)) (Real.exp (2*t) * 2) t := by
  simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp

lemma scaledPair (g h : RiemannianMetric M) (hf : DiffScalar x f)
    (hc : ∀ y u v, h.g y u v = Real.exp (2 * f y) * g.g y u v)
    {X Y : TangentField M} (hx : DiffField x X) (hy : DiffField x Y)
    (v : Tangent M x) :
    d (fun y => h.g y (X y) (Y y)) x v =
      Real.exp (2 * f x) * d (fun y => g.g y (X y) (Y y)) x v +
      g.g x (X x) (Y x) * (Real.exp (2 * f x) * 2 * d f x v) := by
  simp only [hc]
  erw [d_mul ((expDeriv (f x)).differentiableAt.comp_mdifferentiableAt hf)
    (metric_diff g hx hy), chain (expDeriv (f x)) hf]
  rfl

set_option maxHeartbeats 800000 in
theorem connection : Specs.IndexGeometry.GEO12.Conformal.connection := by
  intro M g h f hf hc U ho X Y hX hY x hx
  have fx := diff_scalar_on isOpen_univ (Set.mem_univ x) hf
  have dx := diff_of_smooth ho hx hX
  have dy := diff_of_smooth ho hx hY
  apply metric_ext g x
  intro i
  let Z := extend x (basis x i)
  have dz : DiffField x Z := diff_extend _
  have hz : Z x = basis x i := extend_self _ _
  rw [← hz, map_sub, map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have dual : g.g x (Z x) (gradient g f x) = d f x (Z x) :=
    metricDual M g x (mfderiv M.model 𝓘(ℝ, ℝ) f x).toLinearMap (Z x)
  rw [dual, koszul_field g dx dy dz]
  apply mul_left_cancel₀ (Real.exp_pos (2 * f x)).ne'
  rw [← hc, koszul_field h dx dy dz]
  unfold expression
  rw [scaledPair g h fx hc dy dz, scaledPair g h fx hc dz dx,
    scaledPair g h fx hc dx dy, hc, hc, hc, g.symm x (Y x) (Z x)]
  ring


variable {n : ℕ}

lemma denom_pos (x : E n) : 0 < 1 + x ⬝ᵥ x := by
  have : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

lemma omega_pos (x : E n) : 0 < omega x := div_pos (by norm_num) (denom_pos x)

lemma stereo_unit (x : E n) : ambient (inverseStereo x) (inverseStereo x) = 1 := by
  simp only [ambient, inverseStereo, smul_dotProduct, dotProduct_smul, smul_eq_mul, omega]
  have := (denom_pos x).ne'
  field_simp
  ring

lemma omega_derivative (x : E n) :
    DifferentiableAt ℝ omega x ∧
    ∀ y, fderiv ℝ omega x y = -(omega x ^ 2) * (x ⬝ᵥ y) := by
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin n) _ =>
    (hasFDerivAt_apply (𝕜 := ℝ) i x).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have hq := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).fun_add hs
  have hr : HasDerivAt (fun t : ℝ => 2 / t) ((0 * (1 + x ⬝ᵥ x) - 2 * 1) /
      (1 + x ⬝ᵥ x)^2) (1 + x ⬝ᵥ x) :=
    (hasDerivAt_const _ (2 : ℝ)).fun_div (hasDerivAt_id' _) (denom_pos x).ne'
  have ht := hr.comp_hasFDerivAt x hq
  refine ⟨ht.differentiableAt, fun y => ?_⟩
  rw [show fderiv ℝ omega x = _ from ht.fderiv]
  simp only [smul_apply, add_apply,
    sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, zero_add, Finset.sum_add_distrib,
    omega, dotProduct, div_pow]
  ring

lemma stereo_derivative (x y : E n) :
    fderiv ℝ inverseStereo x y =
      (omega x • y + (-(omega x ^ 2) * (x ⬝ᵥ y)) • x,
        -(-(omega x ^ 2) * (x ⬝ᵥ y))) := by
  have hw := (omega_derivative x).1.hasFDerivAt
  have hd := (hw.smul (hasFDerivAt_id (𝕜 := ℝ) x)).prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub hw)
  rw [show fderiv ℝ inverseStereo x = _ from hd.fderiv]
  simp [ContinuousLinearMap.prod_apply, (omega_derivative x).2]

lemma stereo_metric (x y z : E n) :
    ambient (fderiv ℝ inverseStereo x y) (fderiv ℝ inverseStereo x z) =
      omega x ^ 2 * (y ⬝ᵥ z) := by
  rw [stereo_derivative, stereo_derivative]
  simp only [ambient, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm y x, omega]
  have := (denom_pos x).ne'
  field_simp
  ring

lemma bubble_power (hn : 3 ≤ n) (x : E n) : bubble x ^ p n = omega x ^ n := by
  have h : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n from hn)
  unfold bubble p
  rw [← Real.rpow_mul (omega_pos x).le, ← Real.rpow_natCast]
  congr 1
  field_simp

lemma stereo_mass (hn : 3 ≤ n) (w : E n → ℝ) :
    (∫ x, |w x / bubble x| ^ p n * omega x ^ n) = ∫ x, |w x| ^ p n := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  have b : 0 < bubble x := Real.rpow_pos_of_pos (omega_pos x) _
  rw [abs_div, abs_of_pos b, Real.div_rpow (abs_nonneg _) b.le,
    bubble_power hn, div_mul_cancel₀ _ (pow_ne_zero _ (omega_pos x).ne')]

open MeasureTheory
lemma mul_local {f b : E n → ℝ} {K : Set (E n)} (hk : IsCompact K)
    (hf : MemLp f 2 volume) (hz : ∀ᵐ x, x ∉ K → f x = 0) (hb : Continuous b) :
    MemLp (fun x => b x * f x) 2 volume := by
  obtain ⟨C, hc⟩ := hk.exists_bound_of_continuousOn hb.continuousOn
  apply hf.of_le_mul (c := C) (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [hz] with x h
  by_cases hx : x ∈ K
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc _ hx) (norm_nonneg _)
  simp [h hx]

lemma compact_mul {w b : E n → ℝ} {G : E n → E n}
    (hw : CompactH1 w G) (hb : ContDiff ℝ ∞ b) :
    CompactH1 (b * w) (fun x i => b x * G x i + fderiv ℝ b x (Pi.single i 1) * w x) := by
  have hz : ∀ᵐ x, x ∉ tsupport w → w x = 0 :=
    Filter.Eventually.of_forall fun _ => image_eq_zero_of_notMem_tsupport
  refine ⟨hw.1.mul_left, mul_local hw.1 hw.2.1 hz hb.continuous, fun i => ?_⟩
  let e : E n := Pi.single i 1
  obtain ⟨hi, hi'⟩ := hw.2.2 i
  have hg : ∀ᵐ x, x ∉ tsupport w → G x i = 0 := by
    apply (isClosed_tsupport w).isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hi.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro φ hφ hc hs
    simp only [smul_eq_mul, mul_comm (φ _), hi' φ hφ hc]
    have he : ∀ x, w x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
      intro x
      by_cases h : x ∈ tsupport w
      · have hn : x ∉ tsupport φ := fun ha => hs ha h
        simp [fderiv_of_notMem_tsupport ℝ hn]
      simp [image_eq_zero_of_notMem_tsupport h]
    simp [he]
  have h1 := mul_local hw.1 hi hg hb.continuous
  have h2 := mul_local hw.1 hw.2.1 hz
    ((hb.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e)))
  refine ⟨h1.add h2, fun φ hφ hc => ?_⟩
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hdp : MemLp (fun x => fderiv ℝ φ x e) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  have ha := hi' (b * φ) (hb.mul hφ) hc.mul_left
  have eq : (fun x => w x * fderiv ℝ (b * φ) x e) =
      fun x => b x * w x * fderiv ℝ φ x e + fderiv ℝ b x e * w x * φ x := by
    funext x
    rw [fderiv_mul (hb.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  change (∫ x, G x i * (b * φ) x) = -(∫ x, w x * fderiv ℝ (b * φ) x e) at ha
  erw [eq, integral_add ((mul_local hw.1 hw.2.1 hz hb.continuous).integrable_mul hdp)
    (h2.integrable_mul hp)] at ha
  simp only [add_mul, Pi.mul_apply, e] at ha ⊢
  erw [integral_add (h1.integrable_mul hp) (h2.integrable_mul hp)]
  simp only [← mul_assoc, mul_comm (G _ i) (b _)] at ha
  simp only [Pi.mul_apply, e]
  linarith

lemma bubble_smooth : ContDiff ℝ ∞ (@bubble n) := by
  have hd : ContDiff ℝ ∞ (fun x : E n => 1 + x ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  have ho : ContDiff ℝ ∞ (@omega n) :=
    contDiff_const.div hd (fun x => (denom_pos x).ne')
  exact ho.rpow contDiff_const fun x => (omega_pos x).ne'

lemma stereo_H1 {w : E n → ℝ} {G : E n → E n} (hw : CompactH1 w G) :
    CompactH1 (w / bubble) (fun x => (bubble x)⁻¹ • (G x - (w x / bubble x) •
      (fun i => fderiv ℝ bubble x (Pi.single i 1) : E n))) := by
  have h : ∀ x : E n, bubble x ≠ 0 := fun x =>
    (Real.rpow_pos_of_pos (omega_pos x) _).ne'
  have hb := compact_mul hw (bubble_smooth.inv h)
  have eq : w / bubble = bubble⁻¹ * w := by
    funext x
    simp [div_eq_mul_inv, mul_comm]
  rw [eq]
  convert hb using 1
  funext x i
  have hd := (hasDerivAt_inv (h x)).comp_hasFDerivAt x
    (bubble_smooth.differentiable (by simp) x).hasFDerivAt
  rw [show fderiv ℝ (@bubble n)⁻¹ x = _ from hd.fderiv]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.inv_apply, smul_eq_mul,
    smul_apply, div_eq_mul_inv, ← inv_pow]
  ring


open scoped InnerProductSpace
variable {f g φ : E n → ℝ}
def corr (f g : E n → ℝ) (t : E n) := ∫ x, f x * g (x + t)

lemma corr_cont (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Continuous (corr f g) := by
  let T : E n → C(E n, E n) := fun t => ⟨fun x => x + t, continuous_id.add continuous_const⟩
  have hm : ∀ t, MeasurePreserving (T t) volume volume :=
    fun t => measurePreserving_add_right _ t
  have ht : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.add continuous_fst)
  have hc := (continuous_const (y := hg.toLp g)).compMeasurePreservingLp ht hm (by norm_num)
  apply (hc.inner (𝕜 := ℝ) (continuous_const (y := hf.toLp f))).congr
  intro t
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_compMeasurePreserving (hg.toLp g) (hm t),
    (hm t).quasiMeasurePreserving.ae hg.coeFn_toLp] with x hx hy hz
  rw [Real.inner_apply, hx, hy, mul_comm]
  exact congrArg (f x * ·) hz

lemma corr_int (hf : Integrable f) (hg : Integrable g)
    (hp : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun z : E n × E n => f z.1 * g z.2 * φ (z.2 - z.1)) := by
  obtain ⟨C, hc⟩ := hs.exists_bound_of_continuousOn hp.continuousOn
  apply (hf.mul_prod hg).mul_bdd (c := max C 0)
    (hp.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
  filter_upwards with z
  by_cases h : z.2 - z.1 ∈ tsupport φ
  · exact (hc _ h).trans (le_max_left _ _)
  simp [image_eq_zero_of_notMem_tsupport h]

lemma corr_test (hf : Integrable f) (hg : Integrable g)
    (hp : Continuous φ) (hs : HasCompactSupport φ) :
    (∫ t, φ t • corr f g t) = ∫ x, ∫ y, f x * g y * φ (y - x) := by
  have h := (measurePreserving_prod_add volume volume).integrable_comp_of_integrable
    (corr_int hf hg hp hs)
  simp only [Function.comp_def, add_sub_cancel_left] at h
  simp only [corr, smul_eq_mul, mul_comm (φ _), ← integral_mul_const]
  rw [← integral_integral_swap h]
  apply integral_congr_ae
  filter_upwards with x
  simpa only [add_sub_cancel_left] using
    (integral_add_left_eq_self (fun y => f x * g y * φ (y - x)) x)
variable {F G : E n → E n}

lemma compact_integrable (hf : CompactH1 f F) : Integrable f :=
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    ((hf.2.1.locallyIntegrable (by norm_num)).integrableOn_isCompact hf.1)

lemma grad_integrable (hw : CompactH1 f F) (i : Fin n) :
    Integrable (fun x => F x i) := by
  obtain ⟨hi, hi'⟩ := hw.2.2 i
  have hg : ∀ᵐ x, x ∉ tsupport f → F x i = 0 := by
    apply (isClosed_tsupport f).isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hi.locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro φ hφ hc hs
    simp only [smul_eq_mul, mul_comm (φ _), hi' φ hφ hc]
    have he : ∀ x, f x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
      intro x
      by_cases h : x ∈ tsupport f
      · have hn : x ∉ tsupport φ := fun ha => hs ha h
        simp [fderiv_of_notMem_tsupport ℝ hn]
      simp [image_eq_zero_of_notMem_tsupport h]
    simp [he]
  apply (((hi.locallyIntegrable (by norm_num)).integrableOn_isCompact hw.1).integrable_indicator
    (isClosed_tsupport f).measurableSet).congr
  filter_upwards [hg] with x hx
  by_cases h : x ∈ tsupport f <;> simp [h, hx]

/-- Pair two weak derivatives by testing translations against a smooth kernel.
Continuity of the L² correlation upgrades almost-everywhere equality to equality
at zero, where the two tests occupy the same point. -/
lemma weak_ibp (hf : CompactH1 f F) (hg : CompactH1 g G) (i : Fin n) :
    (∫ x, F x i * g x) = -(∫ x, f x * G x i) := by
  have c := corr_cont (hf.2.2 i).1 hg.2.1
  have d := (corr_cont hf.2.1 (hg.2.2 i).1).neg
  suffices h : corr (fun x => F x i) g = -corr f (fun x => G x i) by
    simpa [corr] using congrFun h 0
  apply (c.ae_eq_iff_eq volume d).mp
  apply ae_eq_of_integral_contDiff_smul_eq c.locallyIntegrable d.locallyIntegrable
  intro φ hp hs
  simp only [Pi.neg_apply, smul_neg, integral_neg]
  rw [corr_test (grad_integrable hf i) (compact_integrable hg) hp.continuous hs,
    corr_test (compact_integrable hf) (grad_integrable hg i) hp.continuous hs,
    integral_integral_swap (corr_int (grad_integrable hf i) (compact_integrable hg)
      hp.continuous hs)]
  let e : E n := Pi.single i 1
  let ψ := fun x => fderiv ℝ φ x e
  have cp : Continuous ψ := (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have sp : HasCompactSupport ψ := hs.fderiv_apply ℝ e
  refine Eq.trans ?_ ((integral_integral_swap (f := fun x y => f x * g y * ψ (y-x)) (corr_int (compact_integrable hf)
    (compact_integrable hg) cp sp)).symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with y
    have h := (hf.2.2 i).2 (φ ∘ fun x => y - x) (by fun_prop)
      (hs.comp_homeomorph (Homeomorph.subLeft y))
    have he (x : E n) : fderiv ℝ (φ ∘ fun z => y - z) x e = -ψ (y - x) := by
      rw [fderiv_comp _ (hp.differentiable (by simp) _) (by fun_prop),
        fderiv_fun_sub (by fun_prop) (by fun_prop)]
      simp [ψ]
    change (∫ x, F x i * φ (y - x)) = -(∫ x, f x * fderiv ℝ (φ ∘ fun z => y - z) x e) at h
    simp only [he, mul_neg, integral_neg, neg_neg] at h
    simp only [mul_right_comm _ (g y), integral_mul_const, h]
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have h := (hg.2.2 i).2 (φ ∘ fun y => y - x) (by fun_prop)
    (hs.comp_homeomorph (Homeomorph.subRight x))
  have he (y : E n) : fderiv ℝ (φ ∘ fun z => z - x) y e = ψ (y - x) := by
    rw [fderiv_comp _ (hp.differentiable (by simp) _) (by fun_prop),
      fderiv_fun_sub (by fun_prop) (by fun_prop)]
    simp [ψ]
  change (∫ y, G y i * φ (y - x)) = -(∫ y, g y * fderiv ℝ (φ ∘ fun z => z - x) y e) at h
  simp only [he] at h
  simp only [mul_assoc, integral_const_mul, h, mul_neg, neg_neg]


def c (n : ℕ) := ((n : ℝ) - 2) / 2

lemma bubble_deriv (x : E n) (i : Fin n) :
    fderiv ℝ bubble x (Pi.single i 1) = -bubble x * c n * omega x * x i := by
  have h := (Real.hasDerivAt_rpow_const (p := c n) (Or.inl (omega_pos x).ne')).comp_hasFDerivAt
    x (omega_derivative x).1.hasFDerivAt
  rw [show fderiv ℝ bubble x = _ from h.fderiv, smul_apply, smul_eq_mul,
    (omega_derivative x).2, dotProduct_single, Real.rpow_sub_one (omega_pos x).ne']
  change _ = -(omega x ^ c n) * _ * _ * _
  have := (omega_pos x).ne'
  field_simp

def cross (w : E n → ℝ) (G : E n → E n) (i : Fin n) (x : E n) :=
  G x i * (omega x * x i * w x) +
    w x * (omega x * x i * G x i + (omega x - omega x ^ 2 * (x i * x i)) * w x)

/-- The cross term after stereographic rescaling is an integrated derivative
of ω xᵢ w². The two factors in the weak pairing are w and ω xᵢ w. -/
lemma cross_zero {w : E n → ℝ} {G : E n → E n} (hw : CompactH1 w G) (i : Fin n) :
    Integrable (cross w G i) ∧ (∫ x, cross w G i x) = 0 := by
  have hd : ContDiff ℝ ∞ (fun x : E n => 1 + x ⬝ᵥ x) := by unfold dotProduct; fun_prop
  have ho : ContDiff ℝ ∞ (@omega n) :=
    contDiff_const.div hd (fun x => (denom_pos x).ne')
  let b := fun x : E n => omega x * x i
  have hb : ContDiff ℝ ∞ b := ho.mul (by fun_prop)
  have he (x : E n) : fderiv ℝ b x (Pi.single i 1) =
      omega x - omega x ^ 2 * (x i * x i) := by
    unfold b
    rw [fderiv_fun_mul (omega_derivative x).1 (hasFDerivAt_apply (𝕜 := ℝ) i x).differentiableAt,
      (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, (omega_derivative x).2, dotProduct_single]
    ring
  have h := compact_mul hw hb
  have H := weak_ibp hw h i
  have h1 := (hw.2.2 i).1.integrable_mul h.2.1
  have h2 := hw.2.1.integrable_mul (h.2.2 i).1
  simp only [he, Pi.mul_apply, b] at H h1 h2
  unfold cross
  refine ⟨h1.add h2, ?_⟩
  erw [integral_add h1 h2]
  simp only [Pi.mul_apply]
  linarith

lemma cross_sum (w : E n → ℝ) (G : E n → E n) (x : E n) :
    ∑ i, cross w G i x =
    2 * omega x * w x * (x ⬝ᵥ G x) +
    ((n : ℝ) * omega x - omega x ^ 2 * (x ⬝ᵥ x)) * w x ^ 2 := by
  calc
    _ = ∑ i, (2 * omega x * w x * (x i * G x i) +
        (omega x - omega x ^ 2 * (x i * x i)) * w x ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold cross
      ring
    _ = _ := by simp [dotProduct, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma weight_square (x : E n) : omega x ^ n = bubble x ^ 2 * omega x ^ 2 := by
  unfold bubble
  rw [← Real.rpow_natCast, ← Real.rpow_natCast (omega x ^ _) 2,
    ← Real.rpow_natCast (omega x) 2, ← Real.rpow_mul (omega_pos x).le,
    ← Real.rpow_add (omega_pos x)]
  congr 1
  push_cast
  ring

lemma potential (hn : 3 ≤ n) (x : E n) :
    a n * c n ^ 2 * omega x ^ 2 * (x ⬝ᵥ x) + (n : ℝ) * (n - 1 : ℝ) * omega x ^ 2 =
    a n * c n * ((n : ℝ) * omega x - omega x ^ 2 * (x ⬝ᵥ x)) := by
  have h : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n from hn)
  have := (denom_pos x).ne'
  unfold a c omega
  field_simp
  ring

def liftedD (w : E n → ℝ) (G : E n → E n) (x : E n) :=
  (bubble x)⁻¹ • (G x - (w x / bubble x) • (fun i => fderiv ℝ bubble x (Pi.single i 1) : E n))

lemma liftedD_eq (w : E n → ℝ) (G : E n → E n) (x : E n) :
    liftedD w G x = (bubble x)⁻¹ • (G x + (w x * c n * omega x) • x) := by
  have hb : 0 < bubble x := Real.rpow_pos_of_pos (omega_pos x) _
  funext i
  simp only [liftedD, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, bubble_deriv]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma energy_point (hn : 3 ≤ n) (w : E n → ℝ) (G : E n → E n) (x : E n) :
    (a n * (liftedD w G x ⬝ᵥ liftedD w G x) / omega x ^ 2 +
      (n : ℝ) * (n - 1 : ℝ) * (w x / bubble x) ^ 2) * omega x ^ n =
    a n * (G x ⬝ᵥ G x) + a n * c n * ∑ i, cross w G i x := by
  have hb : 0 < bubble x := Real.rpow_pos_of_pos (omega_pos x) _
  have ho := omega_pos x
  rw [cross_sum, weight_square, liftedD_eq]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (G x) x]
  field_simp
  linear_combination (w x)^2 * potential hn x

theorem stereographic : Specs.IndexGeometry.GEO12.Conformal.stereographic := by
  intro n hn
  refine ⟨fun x => ⟨stereo_unit x, stereo_metric x⟩, ?_⟩
  intro w G hw _
  refine ⟨stereo_H1 hw, ?_⟩
  change roundQuotient (w / bubble) (liftedD w G) = _
  have hi : Integrable (fun x => G x ⬝ᵥ G x) := by
    unfold dotProduct
    apply integrable_finsetSum
    intro i _
    exact (hw.2.2 i).1.integrable_mul (hw.2.2 i).1
  have hj := integrable_finsetSum Finset.univ (fun i _ => (cross_zero hw i).1)
  unfold roundQuotient
  simp only [Pi.div_apply, energy_point hn, stereo_mass hn]
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul (a n * c n),
    integral_finsetSum _ (fun i _ => (cross_zero hw i).1)]
  simp only [(fun i => (cross_zero hw i).2), Finset.sum_const_zero, mul_zero, add_zero]


section Curvature
open Geometry TensorCalculus Transport.Native
open scoped Topology
variable {M : Manifold} {x : M} {f : M → ℝ} (g h : RiemannianMetric M)

lemma grad_pair (v : Tangent M x) :
    g.g x v (gradient g f x) = d f x v :=
  metricDual M g x (mvfderiv M.model f x).toLinearMap v

lemma grad_smooth (hf : ScalarOn M Set.univ f) : VectorFieldOn M Set.univ (gradient g f) := by
  apply smooth_of_metric g isOpen_univ
  intro B ho _ Z hz
  simp only [grad_pair]
  exact directional_smooth ho (hf.mono (Set.subset_univ _)) hz

def Hess (f : M → ℝ) (x : M) (u v : Tangent M x) :=
  g.g x (leviCivita g (gradient g f) x u) v

lemma twice_f {U : Set M} (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M Set.univ f)
    {X Y : TangentField M} (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    act X (act Y f) x = d f x (nabla g X Y x) + Hess g f x (X x) (Y x) := by
  have hi := compatible M g U ho X Y _ hX hY ((grad_smooth g hf).mono (Set.subset_univ U)) x hx
  simp only [grad_pair] at hi
  rw [g.symm x (Y x)] at hi
  exact hi

def Second (f : M → ℝ) (X Y Z : TangentField M) (x : M) : Tangent M x :=
    nabla g X (nabla g Y Z) x +
    (act X (act Y f) x • Z x + act Y f x • nabla g X Z x) +
    (act X (act Z f) x • Y x + act Z f x • nabla g X Y x) -
    ((g.g x (nabla g X Y x) (Z x) + g.g x (Y x) (nabla g X Z x)) • gradient g f x +
      g.g x (Y x) (Z x) • nabla g X (gradient g f) x)

lemma expand_second {U : Set M} (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M Set.univ f)
    (hc : ∀ y u v, h.g y u v = Real.exp (2 * f y) * g.g y u v)
    {X Y Z : TangentField M} (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) :
    nabla g X (nabla h Y Z) x = Second g f X Y Z x := by
  have he : nabla h Y Z =ᶠ[𝓝 x] nabla g Y Z + act Y f • Z + act Z f • Y -
      (fun y => g.g y (Y y) (Z y)) • gradient g f := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact connection M g h f hf hc U ho Y Z hY hZ y hy
  have dx := diff_of_smooth ho hx hX
  have dy := diff_of_smooth ho hx hY
  have dz := diff_of_smooth ho hx hZ
  have dn := diff_of_smooth ho hx (nabla_smooth g ho hY hZ)
  have dg := diff_of_smooth isOpen_univ (Set.mem_univ x) (grad_smooth g hf)
  have fy : DiffScalar x (act Y f) :=
    diff_scalar_on ho hx (directional_smooth ho (hf.mono (Set.subset_univ U)) hY)
  have fz : DiffScalar x (act Z f) :=
    diff_scalar_on ho hx (directional_smooth ho (hf.mono (Set.subset_univ U)) hZ)
  have fm := metric_diff g dy dz
  have da := mdifferentiableAt_add_section dn (fy.smul_section dz)
  rw [nabla_congr g X he, nabla_sub_right g dx
    (mdifferentiableAt_add_section da (fz.smul_section dy)) (fm.smul_section dg),
    nabla_add_right g dx da (fz.smul_section dy), nabla_add_right g dx dn (fy.smul_section dz),
    nabla_leibniz g fy dx dz, nabla_leibniz g fz dx dy, nabla_leibniz g fm dx dg]
  unfold Second act
  rw [compatible M g U ho X Y Z hX hY hZ x hx]

def schoutenTerm (f : M → ℝ) (x : M) (u v : Tangent M x) :=
  Hess g f x u v - d f x u * d f x v +
    d f x (gradient g f x) / 2 * g.g x u v

lemma d_sum_vec (u v : Tangent M x) : d f x (u + v) = d f x u + d f x v :=
  map_add (mvfderiv M.model f x) _ _
lemma d_sub_vec (u v : Tangent M x) : d f x (u - v) = d f x u - d f x v :=
  map_sub (mvfderiv M.model f x) _ _

/- Expand the iterated covariant derivatives on commuting coordinate fields.
The antisymmetric part is retained until tracing, so Hessian symmetry is unnecessary. -/
set_option maxHeartbeats 1800000 in
lemma rm_exp (hf : ScalarOn M Set.univ f)
    (hc : ∀ y u v, h.g y u v = Real.exp (2 * f y) * g.g y u v)
    (u v w z : Tangent M x) :
    rm h x u v w z = Real.exp (2*f x) * (rm g x u v w z +
      (schoutenTerm g f x u v - schoutenTerm g f x v u) * g.g x w z +
      schoutenTerm g f x u w * g.g x v z - schoutenTerm g f x v w * g.g x u z -
      g.g x v w * schoutenTerm g f x u z + g.g x u w * schoutenTerm g f x v z) := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hu := extend_smooth x u
  have hv := extend_smooth x v
  have hw := extend_smooth x w
  have h1 := connection M g h f hf hc _ ho
  unfold rm
  rw [hc, coordinate_curvature, coordinate_curvature,
    h1 _ _ hu (nabla_smooth h ho hv hw) x hx,
    h1 _ _ hv (nabla_smooth h ho hu hw) x hx,
    expand_second g h ho hx hf hc hu hv hw, expand_second g h ho hx hf hc hv hu hw,
    h1 _ _ hv hw x hx, h1 _ _ hu hw x hx]
  unfold Second
  rw [twice_f g ho hx hf hu hv, twice_f g ho hx hf hv hu,
    twice_f g ho hx hf hu hw, twice_f g ho hx hf hv hw,
    (coordinate_nabla_swap g u v).self_of_nhds]
  simp only [act, schoutenTerm, Hess, nabla, extend_self, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    d_sum_vec, d_sub_vec, d_smul_dir, grad_pair, g.symm x (gradient g f x)]
  simp only [g.symm]
  ring

lemma tr_scale {r : ℝ} (hr : 0 < r) (hs : ∀ u v, h.g x u v = r * g.g x u v)
    (B : Tangent M x → Tangent M x → ℝ) :
    r * traceMetric h x B = traceMetric g x B := by
  have e : gram h x (basis x) = r • gram g x (basis x) := by
    ext i j
    exact hs _ _
  let : Invertible r := invertibleOfNonzero hr.ne'
  unfold traceMetric
  rw [e, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr
    (gramPositive g x (basis x)).det_pos.ne'), invOf_eq_inv]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul]

lemma tr_mul (r : ℝ) (B : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => r * B u v) = r * traceMetric g x B := by
  simp only [traceMetric, Finset.mul_sum, mul_left_comm]

lemma tr_add (A B : Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => A u v + B u v) = traceMetric g x A + traceMetric g x B := by
  simp only [traceMetric, mul_add, Finset.sum_add_distrib]

lemma tr_pair (l : Cotangent M x) (w : Tangent M x) :
    traceMetric g x (fun u v => l u * g.g x w v) = l w := by
  conv_rhs => rw [← (basis x).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change _ = (basis x).coord i w * _
  rw [coord_inverse g, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma tr_g : traceMetric g x (fun u v => g.g x u v) = (M.dim : ℝ) := by
  have he := trace_chart g (mem_extChartAt_source (I := M.model) x) (LinearMap.id)
  simpa [coordField, extend_self, coframe_center, Module.Basis.coord_apply] using he

def termLinear (hf : ScalarOn M Set.univ f) (v : Tangent M x) : Cotangent M x :=
  (g.g x v).comp (leviLinear g (diff_of_smooth isOpen_univ (Set.mem_univ x) (grad_smooth g hf))) -
    d f x v • (mvfderiv M.model f x).toLinearMap +
    (d f x (gradient g f x) / 2) • g.g x v

lemma tr_term (hf : ScalarOn M Set.univ f) (v w : Tangent M x) :
    traceMetric g x (fun u z => schoutenTerm g f x u v * g.g x w z) =
      schoutenTerm g f x w v := by
  have ht (u : Tangent M x) : schoutenTerm g f x u v = termLinear g hf v u := by
    change _ = g.g x v (leviCivita g (gradient g f) x u) - d f x v * d f x u +
      d f x (gradient g f x) / 2 * g.g x v u
    simp only [schoutenTerm, Hess, g.symm, mul_comm]
  simp only [ht, tr_pair]

lemma tr_other (v w : Tangent M x) :
    traceMetric g x (fun u z => g.g x u w * schoutenTerm g f x v z) =
      schoutenTerm g f x v w := by
  let L : Cotangent M x := g.g x (leviCivita g (gradient g f) x v) -
    d f x v • (mvfderiv M.model f x).toLinearMap +
    (d f x (gradient g f x) / 2) • g.g x v
  rw [← trace_swap]
  simp only [g.symm x _ w, mul_comm (g.g x w _)]
  exact tr_pair g L w

lemma ricci_exp (hf : ScalarOn M Set.univ f)
    (hc : ∀ y u v, h.g y u v = Real.exp (2 * f y) * g.g y u v)
    (v w : Tangent M x) :
    ricci h x v w = ricci g x v w + schoutenTerm g f x w v +
      (1 - (M.dim : ℝ)) * schoutenTerm g f x v w -
      traceMetric g x (schoutenTerm g f x) * g.g x v w := by
  unfold ricci
  simp only [rm_exp g h hf hc, tr_mul]
  rw [tr_scale g h (Real.exp_pos _) (hc x)]
  simp only [sub_mul, tr_add, trace_sub, tr_mul, tr_term g hf, tr_other, tr_g]
  rw [← trace_swap g (fun u z => schoutenTerm g f x v u * g.g x w z)]
  have ht : traceMetric g x (fun u z => schoutenTerm g f x v z * g.g x w u) =
      schoutenTerm g f x v w := by
    simp_rw [mul_comm (schoutenTerm g f x v _), g.symm x w]
    exact tr_other g v w
  rw [ht]
  ring

lemma tr_square (f : M → ℝ) :
    traceMetric g x (fun u v => d f x u * d f x v) = d f x (gradient g f x) := by
  have he (u : Tangent M x) : g.g x (gradient g f x) u = d f x u := by
    rw [g.symm, grad_pair]
  have h := tr_pair g (mvfderiv M.model f x).toLinearMap (gradient g f x)
  simp only [he] at h
  exact h

lemma tr_schouten (f : M → ℝ) :
    traceMetric g x (schoutenTerm g f x) = laplacian g f x +
      ((M.dim : ℝ) - 2) / 2 * d f x (gradient g f x) := by
  unfold schoutenTerm
  rw [tr_add, trace_sub, tr_square, tr_mul, tr_g]
  change laplacian g f x - _ + _ = _
  ring

lemma scalar_exp (hf : ScalarOn M Set.univ f)
    (hc : ∀ y u v, h.g y u v = Real.exp (2 * f y) * g.g y u v) (x : M) :
    Real.exp (2 * f x) * scalar h x =
    scalar g x - 2 * (M.dim - 1 : ℝ) * laplacian g f x -
      (M.dim - 1 : ℝ) * (M.dim - 2 : ℝ) * d f x (gradient g f x) := by
  unfold scalar
  rw [tr_scale g h (Real.exp_pos _) (hc x)]
  have hr : ricci h x = _ := funext fun v => funext fun w => ricci_exp g h hf hc v w
  rw [hr]
  rw [trace_sub, tr_add, tr_add, trace_swap g (schoutenTerm g f x), tr_mul, tr_mul, tr_g,
    tr_schouten]
  ring

end Curvature

section Substitution
open Geometry TensorCalculus Transport.Native
variable {M : Manifold} {x : M} {f : M → ℝ} (g : RiemannianMetric M)
lemma div_mul {X : TangentField M} (hf : DiffScalar x f) (hX : DiffField x X) :
    divergence g (f • X) x = d f x (X x) + f x * divergence g X x := by
  have he (u : Tangent M x) : leviCivita g (f • X) x u =
      d f x u • X x + f x • leviCivita g X x u := by
    simpa only [act, nabla, extend_self] using nabla_leibniz g hf (diff_extend u) hX
  simp only [divergence, he, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, tr_add, tr_mul]
  exact congrArg (· + f x * divergence g X x) (tr_pair g (mvfderiv M.model f x).toLinearMap (X x))

lemma log_grad (hf : ScalarOn M Set.univ f) (hp : ∀ x, 0 < f x) (r : ℝ) :
    gradient g (fun y => r * Real.log (f y)) = (fun y => r / f y) • gradient g f := by
  funext x
  apply metric_ext g x
  intro i
  rw [grad_pair, Pi.smul_apply', map_smul, smul_eq_mul, grad_pair]
  have h := chain ((Real.hasDerivAt_log (hp x).ne').const_mul r)
    (diff_scalar_on isOpen_univ (Set.mem_univ x) hf) (basis x i)
  simpa only [div_eq_mul_inv, Function.comp_def] using h

lemma log_lap (hf : ScalarOn M Set.univ f) (hp : ∀ x, 0 < f x) (r : ℝ) :
    laplacian g (fun y => r * Real.log (f y)) x =
      -(r / (f x)^2) * d f x (gradient g f x) + r / f x * laplacian g f x := by
  have hd := (hasDerivAt_const (f x) r).fun_div (hasDerivAt_id' _) (hp x).ne'
  have h := diff_scalar_on isOpen_univ (Set.mem_univ x) hf
  have hb : DiffScalar x (fun y => r / f y) := hd.differentiableAt.comp_mdifferentiableAt h
  unfold laplacian
  rw [log_grad g hf hp, div_mul g hb
    (diff_of_smooth isOpen_univ (Set.mem_univ x) (grad_smooth g hf))]
  erw [chain hd h]
  ring

lemma log_smooth (hf : ScalarOn M Set.univ f) (hp : ∀ x, 0 < f x) (r : ℝ) :
    ScalarOn M Set.univ (fun x => r * Real.log (f x)) := by
  intro x _
  have h : ContDiffAt ℝ ∞ (fun t => r * Real.log t) (f x) :=
    contDiffAt_const.mul (Real.contDiffAt_log.mpr (hp x).ne')
  exact (h.comp_contMDiffAt (hf.contMDiffAt (by simp))).contMDiffWithinAt

lemma scale_exp {t : ℝ} (ht : 0 < t) :
    scale n t = Real.exp (2 * (2 / (n - 2 : ℝ) * Real.log t)) := by
  rw [scale, Real.rpow_def_of_pos ht]
  congr 1
  ring

theorem curvature : Specs.IndexGeometry.GEO12.Conformal.curvature := by
  intro M hn g h v hv hp hc x
  let r := 2 / (M.dim - 2 : ℝ)
  let b := fun y => r * Real.log (v y)
  have he : ∀ y u z, h.g y u z = Real.exp (2 * b y) * g.g y u z := by
    intro y u z
    rw [hc, scale_exp (hp y)]
  have hi := scalar_exp g h (log_smooth hv hp r) he x
  have ha : 2 < (M.dim : ℝ) := by exact_mod_cast (show 2 < M.dim from hn)
  have hpos := hp x
  have hx : p M.dim - 1 = 4 / (M.dim - 2 : ℝ) + 1 := by
    unfold p
    field_simp
    ring
  rw [hx, Real.rpow_add hpos, Real.rpow_one,
    show v x ^ (4 / (M.dim - 2 : ℝ)) = Real.exp (2 * (r * Real.log (v x))) from scale_exp hpos,
    ← mul_assoc, mul_comm (scalar h x), hi, log_lap g hv hp, log_grad g hv hp, Pi.smul_apply']
  have hd := chain ((Real.hasDerivAt_log hpos.ne').const_mul r)
    (diff_scalar_on isOpen_univ (Set.mem_univ x) hv) ((r / v x) • gradient g v x)
  simp only [Function.comp_def, d_smul_dir] at hd
  rw [d_smul_dir, hd]
  unfold a r
  field_simp
  ring

end Substitution

section Volume
open Geometry TensorCalculus Transport.Native
open scoped ENNReal
variable {M : Manifold} {g h : RiemannianMetric M}
local instance measM (N : Manifold) : MeasurableSpace N := borel N
local instance borelM (N : Manifold) : BorelSpace N := ⟨rfl⟩
variable {μ ν : Measure M}
open Sobolev
lemma chart_lintegral {D : PositiveDensity M} (m : DensityMeasure D) (a : M)
    (hr : ContinuousOn (rho D a) (chart a).source)
    {F : M → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in (chart a).source, F x ∂m.μ) =
    ∫⁻ y in (chart a).target, ENNReal.ofReal (rho D a ((chart a).symm y)) *
      F ((chart a).symm y) := by
  let e := chart a
  have ht : MeasurableSet e.target := by
    unfold e chart
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hs : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have he : AEMeasurable e (m.μ.restrict e.source) := (continuousOn_extChartAt a).aemeasurable hs
  have hi : AEMeasurable (F ∘ e.symm) (volume.restrict e.target) :=
    hF.comp_aemeasurable ((continuousOn_extChartAt_symm a).aemeasurable ht)
  have hi' : AEMeasurable (F ∘ e.symm) (Measure.map e (m.μ.restrict e.source)) := by
    rw [m.formula a]
    exact hi.mono_ac (withDensity_absolutelyContinuous _ _)
  have hm := lintegral_map' hi' he
  have hr' : AEMeasurable (fun y => ENNReal.ofReal (rho D a (e.symm y)))
      (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (hr.comp (continuousOn_extChartAt_symm a) e.mapsTo_symm)).aemeasurable ht
  rw [m.formula a, lintegral_withDensity_eq_lintegral_mul₀ hr' hi] at hm
  refine Eq.trans ?_ hm.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  simp [e.left_inv hx]

lemma smooth_cont {v : M → ℝ} (hv : ScalarOn M Set.univ v) : Continuous v :=
  continuousOn_univ.mp hv.continuousOn

/-- Compare the measures on each chart, then use a finite cover. No orientation is needed. -/
lemma volume_change [CompactSpace M] (hn : 3 ≤ M.dim)
    {v : M → ℝ} (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x)
    (hc : Change g h v) (hm : Volume g μ) (hk : Volume h ν) :
    ν = μ.withDensity (fun x => ENNReal.ofReal (v x ^ p M.dim)) := by
  obtain ⟨D,hD,m,rfl⟩ := hm
  obtain ⟨K,hK,k,rfl⟩ := hk
  have hw : Measurable (fun x => ENNReal.ofReal (v x ^ p M.dim)) :=
    (ENNReal.continuous_ofReal.comp ((smooth_cont hv).rpow_const
      (fun x => Or.inl (hp x).ne'))).measurable
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a : M => (chart a).source) (fun a => isOpen_extChartAt_source a)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  have hU := Set.eq_univ_of_univ_subset hs
  apply_fun (fun m : Measure M => m.restrict (⋃ i ∈ s, (chart i).source)) using
    (by intro u t e; simpa only [hU, Measure.restrict_univ] using e)
  apply Measure.restrict_biUnion_finset_congr.mpr
  intro a _
  rw [restrict_withDensity (isOpen_extChartAt_source a).measurableSet]
  apply Measure.ext
  intro B hB
  rw [← lintegral_indicator_one hB, withDensity_apply _ hB, ← lintegral_indicator hB,
    chart_lintegral k a (WeakEmbedding.rho_smooth K a).continuousOn (measurable_one.indicator hB),
    chart_lintegral m a (WeakEmbedding.rho_smooth D a).continuousOn (hw.indicator hB)]
  apply lintegral_congr
  intro y
  have he (x : M) : rho K a x = v x ^ p M.dim * rho D a x := by
    unfold rho
    erw [hD, hK, density M hn g h v hv hp hc, mul_div_assoc]
  rw [he, ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hp _) _).le]
  by_cases hb : (chart a).symm y ∈ B
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, Pi.one_apply, mul_one, mul_comm]
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero, mul_zero]

variable {v u : M → ℝ} {G X : TangentField M}
lemma div_change (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x)
    (hc : Change g h v) (hX : VectorFieldOn M Set.univ X) (x : M) :
    divergence h X x = divergence g X x + p M.dim / v x * d v x (X x) := by
  let r := 2 / (M.dim - 2 : ℝ)
  let b := fun y => r * Real.log (v y)
  have he : ∀ y u z, h.g y u z = Real.exp (2 * b y) * g.g y u z := by
    intro y u z
    rw [hc, scale_exp (hp y)]
  have hj (y : Tangent M x) : leviCivita h X x y =
      leviCivita g X x y + d b x y • X x + d b x (X x) • y -
      g.g x y (X x) • gradient g b x := by
    have ho := isOpen_extChartAt_source (I := M.model) x
    simpa only [nabla, extend_self] using connection M g h b (log_smooth hv hp r)
      he _ ho _ X (extend_smooth x y) (hX.mono (Set.subset_univ _)) x (mem_extChartAt_source x)
  have hd : traceMetric g x (fun y z => d b x y * g.g x (X x) z) = d b x (X x) :=
    tr_pair g (mvfderiv M.model b x).toLinearMap (X x)
  have ht : traceMetric g x (fun y z => g.g x y (X x) * g.g x (gradient g b x) z) =
      d b x (X x) := by
    rw [← trace_swap]
    simp only [g.symm x _ (X x), g.symm x (gradient g b x), grad_pair,
      mul_comm (g.g x (X x) _)]
    exact hd
  have ha := chain ((Real.hasDerivAt_log (hp x).ne').const_mul r)
    (diff_scalar_on isOpen_univ (Set.mem_univ x) hv) (X x)
  change d b x (X x) = _ at ha
  unfold divergence
  simp only [he, tr_mul]
  rw [tr_scale g h (Real.exp_pos _) (he x)]
  change traceMetric g x (fun u v => g.g x (leviCivita h X x u) v) = _
  simp only [hj, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, trace_sub, tr_add, tr_mul, hd, ht, tr_g, ha]
  unfold r p
  ring

lemma div_smooth (g : RiemannianMetric M) (hX : VectorFieldOn M Set.univ X) :
    ScalarOn M Set.univ (divergence g X) := by
  let A := fun x => leviLinear g (diff_of_smooth isOpen_univ (Set.mem_univ x) hX)
  let B : BilinearField M := fun x => (g.g x).comp (A x)
  have hB : bilinearOn Set.univ B := by
    intro U ho hs Y Z hy hz
    exact g.smooth U ho _ _ (nabla_smooth g ho hy (hX.mono hs)) hz
  exact contraction_smooth g B isOpen_univ hB

set_option maxHeartbeats 1200000 in
lemma scalar_smooth (g : RiemannianMetric M) :
    ScalarOn M Set.univ (scalar g) :=
  contraction_smooth g (ricciForm g) isOpen_univ (ricciForm_smooth g)

lemma finite_volume [CompactSpace M] (hm : Volume g μ) : IsFiniteMeasure μ := by
  obtain ⟨D,_,m,rfl⟩ := hm
  have : IsLocallyFiniteMeasure m.μ := by
    constructor
    intro a
    let e := Sobolev.chart a
    have ho : IsOpen e.source := isOpen_extChartAt_source a
    obtain ⟨K,hK,ha,hs⟩ := exists_compact_subset ho (mem_extChartAt_source a)
    refine ⟨K, mem_interior_iff_mem_nhds.mp ha, ?_⟩
    have ht := hK.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)
    have he : AEMeasurable e (m.μ.restrict e.source) := (continuousOn_extChartAt a).aemeasurable ho.measurableSet
    have hi : IntegrableOn (fun y => Sobolev.rho D a (e.symm y)) (e '' K) volume := by
      apply ContinuousOn.integrableOn_compact ht
      have hs' : e '' K ⊆ e.target := Set.image_subset_iff.mpr (e.mapsTo.mono_left hs)
      exact ((WeakEmbedding.rho_smooth D a).continuousOn.comp
        (continuousOn_extChartAt_symm a) e.mapsTo_symm).mono hs'
    have hh := Measure.map_apply_of_aemeasurable he ht.measurableSet
    rw [m.formula a, withDensity_apply _ ht.measurableSet] at hh
    calc
      m.μ K = m.μ.restrict e.source K := by
        rw [Measure.restrict_apply hK.measurableSet, Set.inter_eq_self_of_subset_left hs]
      _ ≤ m.μ.restrict e.source (e ⁻¹' (e '' K)) := measure_mono (Set.subset_preimage_image e K)
      _ < ⊤ := by
        rw [← hh]
        exact (lintegral_mono' (Measure.restrict_mono (Set.Subset.refl _)
          Measure.restrict_le_self) (le_refl _)).trans_lt hi.lintegral_lt_top
  infer_instance

lemma bounded_times [CompactSpace M] {a b : M → ℝ} (ha : Continuous a) (hb : Integrable b μ) :
    Integrable (fun x => a x * b x) μ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  exact hb.bdd_mul ha.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ _))

lemma change_integral {w : M → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (w x))) (b : M → ℝ) :
    (∫ x, b x ∂ν) = ∫ x, w x * b x ∂μ := by
  rw [he, integral_withDensity_eq_integral_toReal_smul₀
    hw.measurable.ennreal_ofReal.aemeasurable (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul]

lemma change_integrable [CompactSpace M] {w : M → ℝ} (hw : Continuous w) (hp : ∀ x, 0 < w x)
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (w x))) {b : M → ℝ} (hb : Integrable b ν) :
    Integrable b μ := by
  rw [he, integrable_withDensity_iff_integrable_smul₀'
    hw.measurable.ennreal_ofReal.aemeasurable (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hb
  simp only [ENNReal.toReal_ofReal (hp _).le, smul_eq_mul] at hb
  exact (bounded_times (hw.inv₀ fun x => (hp x).ne') hb).congr
    (Filter.Eventually.of_forall fun x => inv_mul_cancel_left₀ (hp x).ne' _)
end Volume

section Quotient
open Geometry TensorCalculus Transport.Native
open scoped ENNReal
variable {M : Manifold} {g h : RiemannianMetric M}
attribute [local instance] measM borelM
variable {μ ν : Measure M}

variable {v u : M → ℝ} {G X : TangentField M}

lemma metric_nonneg (g : RiemannianMetric M) (x : M) (y : Tangent M x) :
    0 ≤ g.g x y y := by
  by_cases hy : y = 0
  · simp [hy]
  exact (g.positive x y hy).le

lemma metric_cs (g : RiemannianMetric M) (x : M) (y z : Tangent M x) :
    (g.g x y z)^2 ≤ g.g x z z * g.g x y y := by
  by_cases hz : z = 0
  · simp [hz]
  have h := metric_nonneg g x (g.g x z z • y - g.g x y z • z)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    g.symm x z y] at h
  apply le_of_mul_le_mul_left _ (g.positive x z hz)
  nlinarith

lemma pair_mem [CompactSpace M] (hu : H1 h ν u G) (hX : VectorFieldOn M Set.univ X) :
    MemLp (fun x => h.g x (G x) (X x)) 2 ν := by
  have hm := (hu.2.2 X hX).1.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  apply (bounded_times (smooth_cont (h.smooth _ isOpen_univ X X hX hX)) hu.2.1).mono'
    (hm.pow 2)
  filter_upwards with x
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact metric_cs h x _ _

lemma pow_smooth (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x) (r : ℝ) :
    ScalarOn M Set.univ (fun y => v y ^ r) := by
  intro x _
  have h : ContDiffAt ℝ ∞ (fun t => t ^ r) (v x) :=
    contDiffAt_id.rpow_const_of_ne (hp x).ne'
  exact (h.comp_contMDiffAt (hv.contMDiffAt (by simp))).contMDiffWithinAt

lemma transfer_div (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x)
    (hc : Change g h v) (hX : VectorFieldOn M Set.univ X) (x : M) :
    v x ^ p M.dim * divergence h ((fun y => v y ^ (1 - p M.dim)) • X) x =
      v x * divergence g X x + d v x (X x) := by
  have hd := Real.hasDerivAt_rpow_const (p := 1 - p M.dim) (Or.inl (hp x).ne')
  have dx := diff_scalar_on isOpen_univ (Set.mem_univ x) hv
  have he := chain hd dx (X x)
  simp only [Function.comp_def] at he
  have h1 : v x ^ p M.dim * v x ^ (1 - p M.dim) = v x := by
    rw [← Real.rpow_add (hp x), add_sub_cancel, Real.rpow_one]
  rw [div_mul h (diff_scalar_on isOpen_univ (Set.mem_univ x) (pow_smooth hv hp _))
    (diff_of_smooth isOpen_univ (Set.mem_univ x) hX), div_change hv hp hc hX, he,
    Real.rpow_sub_one (hp x).ne']
  have := hp x
  field_simp
  linear_combination (v x * divergence g X x + d v x (X x)) * h1

def liftGrad (g : RiemannianMetric M) (v u : M → ℝ) (G : TangentField M) :
    TangentField M := fun x => (v x * scale M.dim (v x)) • G x + u x • gradient g v x

lemma lift_pair (hc : Change g h v) (x : M) (Y : Tangent M x) :
    g.g x (liftGrad g v u G x) Y = v x * h.g x (G x) Y + d v x Y * u x := by
  simp only [liftGrad, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hc x, g.symm x (gradient g v x), grad_pair]
  ring

lemma lift_norm (hc : Change g h v) (x : M) :
    g.g x (liftGrad g v u G x) (liftGrad g v u G x) =
      (v x ^ 2 * scale M.dim (v x)) * h.g x (G x) (G x) +
      (2 * v x) * (u x * h.g x (G x) (gradient g v x)) +
      d v x (gradient g v x) * u x ^ 2 := by
  rw [lift_pair hc]
  simp only [liftGrad, d_sum_vec, d_smul_dir, map_add, map_smul, smul_eq_mul,
    hc x, grad_pair]
  ring

lemma lift_test [CompactSpace M] [IsFiniteMeasure μ] (hv : ScalarOn M Set.univ v)
    (hp : ∀ x, 0 < v x) (hc : Change g h v)
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (v x ^ p M.dim)))
    (hu : H1 h ν u G) (hu' : MemLp u 2 μ) (hX : VectorFieldOn M Set.univ X) :
    Integrable (fun x => g.g x (liftGrad g v u G x) (X x)) μ ∧
      (∫ x, g.g x (liftGrad g v u G x) (X x) ∂μ) =
      -(∫ x, (u * v) x * divergence g X x ∂μ) := by
  have hw := smooth_cont (pow_smooth hv hp (p M.dim))
  have hw' : ∀ x, 0 < v x ^ p M.dim := fun x => Real.rpow_pos_of_pos (hp x) _
  have h1 := bounded_times (smooth_cont hv)
    (change_integrable hw hw' he (hu.2.2 X hX).1)
  have h2 := bounded_times (smooth_cont (directional_smooth isOpen_univ hv hX))
    (hu'.integrable (by norm_num))
  have h3 := bounded_times ((smooth_cont hv).mul (smooth_cont (div_smooth g hX)))
    (hu'.integrable (by norm_num))
  let Y := (fun y => v y ^ (1 - p M.dim)) • X
  have hY : VectorFieldOn M Set.univ Y :=
    (pow_smooth hv hp (1 - p M.dim)).smul_section hX
  have H := (hu.2.2 Y hY).2
  rw [change_integral hw hw' he, change_integral hw hw' he] at H
  have e1 (x : M) : v x ^ p M.dim * h.g x (G x) (Y x) = v x * h.g x (G x) (X x) := by
    simp only [Y, Pi.smul_apply', map_smul, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_add (hp x), add_sub_cancel, Real.rpow_one]
  have e2 (x : M) : v x ^ p M.dim * (u x * divergence h Y x) =
      v x * divergence g X x * u x + d v x (X x) * u x := by
    rw [mul_left_comm, transfer_div hv hp hc hX]
    ring
  simp only [e1, e2] at H
  erw [integral_add h3 h2] at H
  simp only [lift_pair hc]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, H]
  simp only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm]
  ring

lemma transfer_lp [CompactSpace M] (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x)
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (v x ^ p M.dim)))
    (hu : MemLp u 2 ν) : MemLp u 2 μ := by
  have hw := smooth_cont (pow_smooth hv hp (p M.dim))
  have hw' : ∀ x, 0 < v x ^ p M.dim := fun x => Real.rpow_pos_of_pos (hp x) _
  have ha : μ ≪ ν := by
    rw [he]
    exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hw' x)).ne')
  exact (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable.mono_ac ha)).mpr
    (change_integrable hw hw' he hu.integrable_sq)

lemma lift_H1 [CompactSpace M] [IsFiniteMeasure μ] (hv : ScalarOn M Set.univ v)
    (hp : ∀ x, 0 < v x) (hc : Change g h v)
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (v x ^ p M.dim)))
    (hu : H1 h ν u G) : H1 g μ (u * v) (liftGrad g v u G) := by
  have hw := smooth_cont (pow_smooth hv hp (p M.dim))
  have hw' : ∀ x, 0 < v x ^ p M.dim := fun x => Real.rpow_pos_of_pos (hp x) _
  have hu' := transfer_lp hv hp he hu.1
  have cv := smooth_cont hv
  refine ⟨?_, ?_, fun X hX => lift_test hv hp hc he hu hu' hX⟩
  · apply (memLp_two_iff_integrable_sq (hu'.aestronglyMeasurable.mul cv.aestronglyMeasurable)).mpr
    exact (bounded_times (cv.pow 2) hu'.integrable_sq).congr
      (Filter.Eventually.of_forall fun x => by simp [mul_pow, mul_comm])
  have cs : Continuous (fun x => scale M.dim (v x)) := smooth_cont (pow_smooth hv hp _)
  have h1 := bounded_times ((cv.pow 2).mul cs) (change_integrable hw hw' he hu.2.1)
  have h2 := bounded_times ((continuous_const (y := (2 : ℝ))).mul cv)
    (change_integrable hw hw' he (hu.1.integrable_mul (pair_mem hu (grad_smooth g hv))))
  have h3 := bounded_times (smooth_cont (directional_smooth isOpen_univ hv (grad_smooth g hv)))
    hu'.integrable_sq
  simp only [lift_norm hc]
  exact (h1.add h2).add h3

lemma weight_id (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    t ^ p n = t ^ 2 * scale n t := by
  have h : 2 < (n : ℝ) := by exact_mod_cast (show 2 < n from hn)
  rw [scale, ← Real.rpow_natCast t 2, ← Real.rpow_add ht]
  unfold p
  congr 1
  push_cast
  field_simp
  ring

/-- Integrated product rule for u²X. This is proved in the final localization
argument using weak derivatives of two compactly supported chart representatives. -/
def SquareRule (h : RiemannianMetric M) (ν : Measure M) (u : M → ℝ) (G : TangentField M) :=
  ∀ X, VectorFieldOn M Set.univ X →
    (∫ x, (2 * u x * h.g x (G x) (X x) + u x ^ 2 * divergence h X x) ∂ν) = 0

lemma energy_change (hn : 3 ≤ M.dim)
    (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x) (hc : Change g h v)
    (x : M) :
    let Y := (fun y => v y ^ (1 - p M.dim)) • gradient g v
    a M.dim * g.g x (liftGrad g v u G x) (liftGrad g v u G x) + scalar g x * (u * v) x ^ 2 =
      v x ^ p M.dim * (a M.dim * h.g x (G x) (G x) + scalar h x * u x ^ 2) +
      a M.dim * (v x ^ p M.dim * (2 * u x * h.g x (G x) (Y x) + u x ^ 2 * divergence h Y x)) := by
  intro Y
  have h1 := transfer_div hv hp hc (grad_smooth g hv) x
  have h2 := curvature M hn g h v hv hp hc x
  rw [Real.rpow_sub_one (hp x).ne', ← mul_div_assoc, div_eq_iff (hp x).ne'] at h2
  have h3 : v x ^ p M.dim * h.g x (G x) (Y x) =
      v x * h.g x (G x) (gradient g v x) := by
    simp only [Y, Pi.smul_apply', map_smul, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_add (hp x), add_sub_cancel, Real.rpow_one]
  rw [lift_norm hc, ← weight_id hn (hp x), Pi.mul_apply]
  unfold laplacian at h2
  dsimp only [Y] at *
  linear_combination -u x ^ 2 * h2 - a M.dim * u x ^ 2 * h1 - 2 * a M.dim * u x * h3

lemma quotient_change [CompactSpace M] (hn : 3 ≤ M.dim)
    (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x) (hc : Change g h v)
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (v x ^ p M.dim)))
    (hu : H1 h ν u G) (hr : SquareRule h ν u G) :
    quotient h ν u G = quotient g μ (u * v) (liftGrad g v u G) := by
  have hw := smooth_cont (pow_smooth hv hp (p M.dim))
  have hw' : ∀ x, 0 < v x ^ p M.dim := fun x => Real.rpow_pos_of_pos (hp x) _
  let X := (fun y => v y ^ (1 - p M.dim)) • gradient g v
  have hx : VectorFieldOn M Set.univ X :=
    (pow_smooth hv hp _).smul_section (grad_smooth g hv)
  have ha : Integrable (fun x => a M.dim * h.g x (G x) (G x) + scalar h x * u x ^ 2) ν :=
    (hu.2.1.const_mul _).add (bounded_times (smooth_cont (scalar_smooth h)) hu.1.integrable_sq)
  have hb : Integrable (fun x => 2 * u x * h.g x (G x) (X x) + u x ^ 2 * divergence h X x) ν := by
    have hi := bounded_times (smooth_cont (div_smooth h hx)) hu.1.integrable_sq
    exact ((hu.1.const_mul 2).integrable_mul (pair_mem hu hx)).add
      (hi.congr (Filter.Eventually.of_forall fun _ => mul_comm _ _))
  have hm : (∫ x, |u x| ^ p M.dim ∂ν) = ∫ x, |(u * v) x| ^ p M.dim ∂μ := by
    rw [change_integral hw hw' he]
    apply integral_congr_ae
    filter_upwards with x
    rw [Pi.mul_apply, abs_mul, abs_of_pos (hp x), Real.mul_rpow (abs_nonneg _) (hp x).le,
      mul_comm]
  unfold quotient
  rw [hm]
  congr 1
  have hz := hr X hx
  have ht := integral_add ha (hb.const_mul (a M.dim))
  rw [integral_const_mul, hz, mul_zero, add_zero] at ht
  refine ht.symm.trans ?_
  rw [change_integral hw hw' he]
  apply integral_congr_ae
  filter_upwards with x
  rw [energy_change hn hv hp hc]
  dsimp only [X]
  ring

lemma invariance_of_square (hr : ∀ (M : Manifold), Closed M → ∀ (h : RiemannianMetric M)
    (ν : Measure M), Volume h ν → ∀ u G, H1 h ν u G → SquareRule h ν u G) :
    Specs.IndexGeometry.GEO12.Conformal.invariance := by
  intro M hM hn g h v hv hp hc μ ν hm hk u G hu hu0
  have := hM.1
  have := finite_volume hm
  have he := volume_change hn hv hp hc hm hk
  refine ⟨lift_H1 hv hp hc he hu, ?_, quotient_change hn hv hp hc he hu (hr M hM h ν hk u G hu)⟩
  intro hz
  have ha : ν ≪ μ := he.symm ▸ withDensity_absolutelyContinuous _ _
  apply hu0
  filter_upwards [ha.ae_eq hz] with x hx
  simpa [Pi.mul_apply, (hp x).ne'] using hx
end Quotient

section Localization
open Geometry TensorCalculus Transport.Native
open scoped ENNReal
variable {M : Manifold} {g h : RiemannianMetric M}
attribute [local instance] measM borelM
variable {μ ν : Measure M}

variable {v u : M → ℝ} {G X : TangentField M}

open WeakEmbedding
open scoped Topology _root_.Manifold
set_option maxHeartbeats 800000
lemma frame_coord {a x : M} (hx : x ∈ (Sobolev.chart a).source) (i : Fin M.dim) :
    coordinateFrame a x i = coordField a i x := by
  let e := trivializationAt (Model M) (TangentSpace M.model) a
  have he : x ∈ e.baseSet := by rwa [Sobolev.chart, extChartAt_source] at hx
  let L := e.linearEquivAt (R := ℝ) x he
  have H (v : Tangent M x) : L v = components a x v := by
    change tangentCoordChange M.model x a x v = _
    unfold components
    rw [mfderiv]
    rw [ite_eq_left (mdifferentiableAt_extChartAt (by simpa [Sobolev.chart] using hx))]
    rfl
  apply L.injective
  rw [H (coordField a i x)]
  have hc : components a x (coordField a i x) = components a a (basis a i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [hc, coord_basis]
  unfold coordinateFrame
  dsimp only
  erw [dite_eq_left he, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]

variable {D : PositiveDensity M} {a x : M}
lemma rho_genome (hD : D.value = volumeDensity g) (hx : x ∈ (Sobolev.chart a).source) :
    Sobolev.rho D a x = P202.ScalarData.rho (Transport.metric g) (Transport.index a) x := by
  rw [rho_eq_frame D a x hx, hD]
  unfold volumeDensity P202.ScalarData.rho
  congr 2
  ext i j
  have hx' : x ∈ (Atlas.chart M a).source := by simpa [Sobolev.chart, Atlas.chart] using hx
  unfold gram P202.LeviCivitaData.metricMatrix
  rw [Matrix.of_apply, frame_coord hx, frame_coord hx,
    ← Transport.frame_eq a x hx', ← Transport.frame_eq a x hx']
  exact (Transport.pairing_eq g x _ _).symm

lemma div_coord (hD : D.value = volumeDensity g) (hx : x ∈ (Sobolev.chart a).source)
    (i : Fin M.dim) :
    divergence g (coordField a i) x =
    (Sobolev.rho D a x)⁻¹ * d (Sobolev.rho D a) x (coordField a i x) := by
  have hx' : x ∈ (Atlas.chart M a).source := by simpa [Sobolev.chart, Atlas.chart] using hx
  let y : (Transport.TB M).baseSet (Transport.index a) := ⟨x, by rwa [Transport.base]⟩
  have H := P202.Geometry.ScalarCalculus.christoffel_rho P202.Geometry.LeviCivita.christoffel_formula
    (Transport.metric g) (Transport.connection g) (Transport.isLeviCivita g) (Transport.index a) y i
  have ho : IsOpen (Sobolev.chart a).source := isOpen_extChartAt_source a
  have hs : ScalarOn M (Sobolev.chart a).source
      (P202.ScalarData.rho (Transport.metric g) (Transport.index a)) :=
    (rho_smooth D a).congr fun _ hy => (rho_genome hD hy).symm
  have he := d_congr (Filter.eventuallyEq_of_mem (ho.mem_nhds hx)
    (fun _ hy => rho_genome hD hy)) (coordField a i x)
  rw [rho_genome hD hx, he, ← Transport.derivative_eq ho hs hx]
  have ht := trace_chart g hx (leviLinear g (diff_of_smooth ho hx (extend_smooth a (basis a i))))
  refine ht.trans ?_
  simp only [Transport.christoffel_eq, P202.ScalarData.coordinateDerivative, y,
    ← Transport.frame_eq a x hx'] at H
  exact H

open Sobolev

lemma target_meas (a : M) : MeasurableSet (Sobolev.chart a).target := by
  rw [Sobolev.chart, extChartAt_target]
  exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
    M.model.isClosed_range.measurableSet

lemma chart_integral (m : DensityMeasure D) (a : M) {F : M → ℝ} (hf : Integrable F m.μ)
    (hs : ∀ x ∉ (Sobolev.chart a).source, F x = 0) {P : E M.dim → ℝ}
    (ht : ∀ y ∉ (Sobolev.chart a).target, P y = 0)
    (he : ∀ x ∈ (Sobolev.chart a).source, P (Sobolev.chart a x) = rho D a x * F x) :
    Integrable P ∧ (∫ y, P y) = ∫ x, F x ∂m.μ := by
  let e := Sobolev.chart a
  let r := fun y => ENNReal.ofReal (rho D a (e.symm y))
  have ho : MeasurableSet e.source := (isOpen_extChartAt_source a).measurableSet
  have hT := target_meas a
  have hm : AEMeasurable e (m.μ.restrict e.source) := (continuousOn_extChartAt a).aemeasurable ho
  have hi : AEMeasurable e.symm ((volume.restrict e.target).withDensity r) :=
    ((continuousOn_extChartAt_symm a).aemeasurable hT).mono_ac (withDensity_absolutelyContinuous _ _)
  have hr : AEMeasurable r (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((rho_smooth D a).continuousOn.comp (continuousOn_extChartAt_symm a) e.mapsTo_symm)).aemeasurable hT
  have hmap : Measure.map e.symm ((volume.restrict e.target).withDensity r) =
      m.μ.restrict e.source := by
    rw [show (volume.restrict e.target).withDensity r = _ from (m.formula a).symm]
    have hi' : AEMeasurable e.symm (Measure.map e (m.μ.restrict e.source)) := by
      rw [m.formula a]; exact hi
    rw [hi'.map_map_of_aemeasurable hm]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem ho] with x hx
    exact e.left_inv hx
  have hfi : Integrable F (Measure.map e.symm ((volume.restrict e.target).withDensity r)) :=
    hmap.symm ▸ hf.restrict
  have hp : (fun y => (r y).toReal • (F ∘ e.symm) y) =ᵐ[volume.restrict e.target] P := by
    filter_upwards [ae_restrict_mem hT] with y hy
    have hy' := e.map_target hy
    have hy'' := he _ hy'
    rw [e.right_inv hy] at hy''
    simpa only [r, Function.comp_apply, ENNReal.toReal_ofReal (rho_positive D a _ hy').le,
      smul_eq_mul] using hy''.symm
  have hn : ∀ᵐ y ∂volume.restrict e.target, r y < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hP : Integrable P (volume.restrict e.target) :=
    ((integrable_withDensity_iff_integrable_smul₀' hr hn).mp (hfi.comp_aemeasurable hi)).congr hp
  refine ⟨(integrableOn_iff_integrable_of_support_subset (Function.support_subset_iff'.mpr ht)).mp hP, ?_⟩
  have heq := integral_map hi hfi.aestronglyMeasurable
  rw [hmap, integral_withDensity_eq_integral_toReal_smul₀ hr hn] at heq
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ht,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  exact (integral_congr_ae hp.symm).trans heq.symm

/- Coordinate representative including the density factor. The weak derivative
of ρbu in direction i includes the divergence of b times the coordinate field. -/
open scoped Classical in
def localRep (D : PositiveDensity M) (a : M) (F : M → ℝ) : E M.dim → ℝ :=
  (Sobolev.chart a).target.indicator (fun y =>
    rho D a ((Sobolev.chart a).symm y) * F ((Sobolev.chart a).symm y))

lemma rep_zero {y : E M.dim} (hy : y ∉ (Sobolev.chart a).target) (F : M → ℝ) :
    localRep D a F y = 0 := Set.indicator_of_notMem hy _

lemma rep_eq (hx : x ∈ (Sobolev.chart a).source) (F : M → ℝ) :
    localRep D a F (Sobolev.chart a x) = rho D a x * F x := by
  rw [localRep, Set.indicator_of_mem ((Sobolev.chart a).map_source hx),
    (Sobolev.chart a).left_inv hx]

lemma rep_support {K : Set M} (hk : IsCompact K) (hs : K ⊆ (Sobolev.chart a).source)
    {F : M → ℝ} (hz : ∀ x ∉ K, F x = 0) : HasCompactSupport (localRep D a F) := by
  have ht := hk.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)
  apply ht.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ ht.isClosed
  intro y hy
  have hm : y ∈ (Sobolev.chart a).target := by
    by_contra h; exact hy (rep_zero h _)
  refine ⟨_, ?_, (Sobolev.chart a).right_inv hm⟩
  by_contra h
  apply hy
  rw [localRep, Set.indicator_of_mem hm, hz _ h, mul_zero]

lemma rep_lp [CompactSpace M] (m : DensityMeasure D) {K : Set M}
    (hk : IsCompact K) (hs : K ⊆ (Sobolev.chart a).source)
    {F : M → ℝ} (hz : ∀ x ∉ K, F x = 0) (hf : MemLp F 2 m.μ) [IsFiniteMeasure m.μ] :
    MemLp (localRep D a F) 2 volume := by
  have h0 : ∀ x ∉ (Sobolev.chart a).source, F x = 0 := fun x h => hz x (mt (@hs x) h)
  have hi := (chart_integral m a (hf.integrable (by norm_num)) h0
    (fun y hy => rep_zero hy F) (fun x hx => rep_eq hx F)).1
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  let b := K.indicator (rho D a)
  have hρ := (rho_smooth D a).continuousOn.mono hs
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hρ
  have hb : Integrable (fun x => b x * F x ^ 2) m.μ := by
    refine hf.integrable_sq.bdd_mul (c := max C 0) ?_ ?_
    · exact (aestronglyMeasurable_indicator_iff hk.measurableSet).mpr
        (hρ.aestronglyMeasurable hk.measurableSet)
    filter_upwards with x
    by_cases h : x ∈ K
    · rw [show b x = _ from Set.indicator_of_mem h (rho D a)]
      exact (hC x h).trans (le_max_left _ _)
    simp [b,h]
  refine (chart_integral m a hb (fun x hx => by rw [h0 x hx]; ring)
    (fun y hy => by rw [rep_zero hy]; norm_num) ?_).1
  intro x hx
  rw [rep_eq hx]
  by_cases h : x ∈ K
  · rw [show b x = _ from Set.indicator_of_mem h (rho D a)]
    ring
  rw [hz x h]; ring

lemma smul_patch {b : M → ℝ} (hb : ScalarOn M (Sobolev.chart a).source b)
    (hs : tsupport b ⊆ (Sobolev.chart a).source)
    (hX : VectorFieldOn M (Sobolev.chart a).source X) :
    VectorFieldOn M Set.univ (b • X) := by
  exact (hb.smul_section_of_tsupport (isOpen_extChartAt_source a) hs hX).contMDiffOn

lemma div_congr {Y : TangentField M} (g : RiemannianMetric M) (he : X =ᶠ[𝓝 x] Y) :
    divergence g X x = divergence g Y x := by
  have h (u : Tangent M x) : leviCivita g X x u = leviCivita g Y x u := by
    simpa only [nabla, extend_self] using nabla_congr g (Geometry.extend x u) he
  simp only [divergence, h]

lemma div_zero (g : RiemannianMetric M) (hz : X =ᶠ[𝓝 x] 0) : divergence g X x = 0 := by
  rw [div_congr g hz]
  have h0 : VectorFieldOn M Set.univ (0 : TangentField M) :=
    (Bundle.contMDiff_zeroSection ℝ (Tangent M)).contMDiffOn
  have hd := diff_of_smooth isOpen_univ (Set.mem_univ x) h0
  have h (v : Tangent M x) : leviCivita g 0 x v = 0 := by
    have he := nabla_add_right g (diff_extend v) hd hd
    simp only [zero_add, nabla, extend_self] at he
    exact (add_left_cancel (by simpa using he : leviCivita g 0 x v + 0 =
      leviCivita g 0 x v + leviCivita g 0 x v)).symm
  suffices divergence g (0 : TangentField M) x = 0 from this
  simp only [divergence, h, map_zero, LinearMap.zero_apply]
  simp [traceMetric]

lemma scalar_patch {b : M → ℝ} (hb : ScalarOn M (Sobolev.chart a).source b)
    (hs : tsupport b ⊆ (Sobolev.chart a).source) : ScalarOn M Set.univ b := by
  intro x _
  by_cases hx : x ∈ (Sobolev.chart a).source
  · exact (hb.contMDiffAt ((isOpen_extChartAt_source a).mem_nhds hx)).contMDiffWithinAt
  exact (contMDiffAt_const.congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))).contMDiffWithinAt

lemma d_pull (hx : x ∈ (Sobolev.chart a).source) (i : Fin M.dim)
    {φ : E M.dim → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    d (φ ∘ Sobolev.chart a) x (coordField a i x) =
      fderiv ℝ φ (Sobolev.chart a x) (Pi.single i 1) := by
  have hm : MDifferentiableAt M.model 𝓘(ℝ, Model M) (Sobolev.chart a) x :=
    mdifferentiableAt_extChartAt (by simpa [Sobolev.chart] using hx)
  have he : components a x (coordField a i x) = components a a (basis a i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [coord_basis] at he
  unfold d
  rw [mfderiv_comp_apply x (hφ.differentiable (by simp) _).mdifferentiableAt hm,
    mfderiv_eq_fderiv]
  change fderiv ℝ φ _ (components a x (coordField a i x)) = _
  rw [he, Pi.basisFun_apply]
end Localization

section WeakProduct
open Geometry TensorCalculus Transport.Native
open scoped ENNReal
variable {M : Manifold} {g h : RiemannianMetric M}
attribute [local instance] measM borelM
variable {μ ν : Measure M}

variable {v u : M → ℝ} {G X : TangentField M}

open WeakEmbedding
open scoped Topology _root_.Manifold
set_option maxHeartbeats 800000
open Sobolev
variable {D : PositiveDensity M} {a x : M}

variable {b : M → ℝ} {m : DensityMeasure D}
lemma vanish_smul {b : M → ℝ} (hx : x ∉ tsupport b) (X : TangentField M) :
    b • X =ᶠ[𝓝 x] (0 : TangentField M) := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  rw [Pi.smul_apply', hy, Pi.zero_apply, zero_smul]
  rfl

def flux (g : RiemannianMetric M) (u : M → ℝ) (G X : TangentField M) (x : M) :=
  g.g x (G x) (X x) + u x * divergence g X x

lemma flux_zero (hz : X =ᶠ[𝓝 x] (0 : TangentField M)) :
    flux g u G X x = 0 := by
  rw [flux, div_zero g hz, hz.self_of_nhds]
  simp

lemma flux_lp [CompactSpace M] (hu : H1 g m.μ u G) (hX : VectorFieldOn M Set.univ X) :
    MemLp (flux g u G X) 2 m.μ := by
  apply (pair_mem hu hX).add
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (div_smooth g hX).continuousOn
  apply hu.1.of_le_mul (c := C)
    (hu.1.aestronglyMeasurable.mul (smooth_cont (div_smooth g hX)).aestronglyMeasurable)
  filter_upwards with y
  rw [Pi.mul_apply, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC y (Set.mem_univ _)) (norm_nonneg _)

lemma flux_vanish [CompactSpace M] [IsFiniteMeasure m.μ]
    (hu : H1 g m.μ u G) (hX : VectorFieldOn M Set.univ X) :
    (∫ x, flux g u G X x ∂m.μ) = 0 := by
  have hd := bounded_times (smooth_cont (div_smooth g hX)) (hu.1.integrable (by norm_num))
  have hi : Integrable (fun x => u x * divergence g X x) m.μ :=
    hd.congr (Filter.Eventually.of_forall fun _ => mul_comm _ _)
  unfold flux
  rw [integral_add (hu.2.2 X hX).1 hi, (hu.2.2 X hX).2, neg_add_cancel]

lemma flux_mul {q : M → ℝ} (hb : DiffScalar x q) (hX : DiffField x X) :
    flux g u G (q • X) x = q x * flux g u G X x + u x * d q x (X x) := by
  unfold flux
  rw [div_mul g hb hX, Pi.smul_apply', map_smul, smul_eq_mul]
  ring

lemma rep_h1 [CompactSpace M] [IsFiniteMeasure m.μ]
    (hu : H1 g m.μ u G) (hb : ScalarOn M (Sobolev.chart a).source b)
    (hs : tsupport b ⊆ (Sobolev.chart a).source) :
    CompactH1 (localRep D a (b * u))
      (fun y i => localRep D a (flux g u G (b • coordField a i)) y) := by
  have hk := (isClosed_tsupport b).isCompact
  have hz (x) (hx : x ∉ tsupport b) : (b * u) x = 0 := by
    rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hbu : MemLp (b * u) 2 m.μ := by
    have h := scalar_patch hb hs
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
    apply hu.1.of_le_mul (c := C) ((smooth_cont h).aestronglyMeasurable.mul hu.1.aestronglyMeasurable)
    filter_upwards with y
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC y (Set.mem_univ _)) (norm_nonneg _)
  have hw := rep_lp m hk hs hz hbu
  refine ⟨rep_support hk hs hz, hw, fun i => ?_⟩
  let Y := b • coordField a i
  have hy : VectorFieldOn M Set.univ Y := smul_patch hb hs (extend_smooth a (basis a i))
  have hi := rep_lp m hk hs (fun x hx => flux_zero (vanish_smul hx (coordField a i))) (flux_lp hu hy)
  refine ⟨hi, fun φ hφ hc => ?_⟩
  let q := φ ∘ Sobolev.chart a
  have ho : IsOpen (Sobolev.chart a).source := isOpen_extChartAt_source a
  have hq : ScalarOn M (Sobolev.chart a).source q := by
    intro x hx
    have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (Sobolev.chart a) x :=
      contMDiffAt_extChartAt' (by simpa [Sobolev.chart] using hx)
    exact (hφ.contMDiff.contMDiffAt.comp x he).contMDiffWithinAt
  have hqY : VectorFieldOn M Set.univ (q • Y) := by
    unfold Y
    rw [← mul_smul]
    exact smul_patch (hq.mul hb) (tsupport_mul_subset_right.trans hs) (extend_smooth a _)
  let e : E M.dim := Pi.single i 1
  have H : (∫ y, localRep D a (flux g u G Y) y * φ y +
      localRep D a (b * u) y * fderiv ℝ φ y e) = 0 := by
    refine Eq.trans (chart_integral m a ((flux_lp hu hqY).integrable (by norm_num)) ?_ ?_ ?_).2
      (flux_vanish hu hqY)
    · intro x hx
      apply flux_zero
      filter_upwards [vanish_smul (mt (@hs x) hx) (coordField a i)] with y hy'
      rw [Pi.smul_apply', show Y y = 0 from hy', smul_zero]
      rfl
    · intro y hy'
      rw [rep_zero hy', rep_zero hy', zero_mul, zero_mul, add_zero]
    intro x hx
    rw [rep_eq hx, rep_eq hx, flux_mul (diff_scalar_on ho hx hq)
      (diff_of_smooth isOpen_univ (Set.mem_univ x) hy)]
    have hd : d q x (Y x) = b x * fderiv ℝ φ (Sobolev.chart a x) e := by
      unfold Y q
      rw [Pi.smul_apply', d_smul_dir, d_pull hx i hφ]
    rw [hd, Pi.mul_apply]
    change _ = _ * (φ _ * _ + _)
    ring
  have hp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hd : MemLp (fun y => fderiv ℝ φ y e) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  erw [integral_add (hi.integrable_mul hp) (hw.integrable_mul hd)] at H
  exact eq_neg_of_add_eq_zero_left H

def squareFlux (g : RiemannianMetric M) (u : M → ℝ) (G X : TangentField M) (x : M) :=
  2 * u x * g.g x (G x) (X x) + u x ^ 2 * divergence g X x

lemma square_int [CompactSpace M] (hu : H1 g m.μ u G) (hX : VectorFieldOn M Set.univ X) :
    Integrable (squareFlux g u G X) m.μ := by
  have hi := bounded_times (smooth_cont (div_smooth g hX)) hu.1.integrable_sq
  exact ((hu.1.const_mul 2).integrable_mul (pair_mem hu hX)).add
    (hi.congr (Filter.Eventually.of_forall fun _ => mul_comm _ _))

lemma square_zero (hz : X =ᶠ[𝓝 x] (0 : TangentField M)) :
    squareFlux g u G X x = 0 := by
  rw [squareFlux, div_zero g hz, hz.self_of_nhds]
  simp

/-- Each representative carries one factor of ρ. One factor accounts for
the volume measure and the other is included in the vector field. -/
lemma square_factor (hD : D.value = volumeDensity g)
    (hx : x ∈ (Sobolev.chart a).source) (i : Fin M.dim)
    {b t : M → ℝ} (hb : DiffScalar x b) (ht : DiffScalar x t) :
    squareFlux g u G ((fun x => rho D a x * b x * t x) • coordField a i) x =
    rho D a x * (flux g u G (b • coordField a i) x * (t * u) x +
      (b * u) x * flux g u G (t • coordField a i) x) := by
  have hr := diff_scalar_on (isOpen_extChartAt_source a) hx (rho_smooth D a)
  have hy := diff_of_smooth (isOpen_extChartAt_source a) hx (extend_smooth a (basis a i))
  change DiffField x (coordField a i) at hy
  have hp := rho_positive D a x hx
  erw [squareFlux, flux_mul hb hy, flux_mul ht hy, div_mul g ((hr.mul hb).mul ht) hy,
    d_mul (hr.mul hb) ht, d_mul hr hb, Pi.smul_apply', map_smul, smul_eq_mul]
  unfold flux
  rw [div_coord hD hx]
  simp only [Pi.mul_apply]
  field_simp
  ring

lemma square_product [CompactSpace M] [IsFiniteMeasure m.μ]
    (hu : H1 g m.μ u G) (hD : D.value = volumeDensity g)
    {b t : M → ℝ} (hb : ScalarOn M (Sobolev.chart a).source b)
    (hs : tsupport b ⊆ (Sobolev.chart a).source)
    (ht : ScalarOn M (Sobolev.chart a).source t) (hs' : tsupport t ⊆ (Sobolev.chart a).source)
    (i : Fin M.dim) :
    (∫ x, squareFlux g u G ((fun x => rho D a x * b x * t x) • coordField a i) x ∂m.μ) = 0 := by
  have ho : IsOpen (Sobolev.chart a).source := isOpen_extChartAt_source a
  let q := fun x => rho D a x * b x * t x
  have hq : ScalarOn M (Sobolev.chart a).source q := ((rho_smooth D a).mul hb).mul ht
  have hqs : tsupport q ⊆ (Sobolev.chart a).source :=
    (tsupport_mul_subset_right (f := fun x => rho D a x * b x)).trans hs'
  have hy := smul_patch hq hqs (extend_smooth a (basis a i))
  have h1 := rep_h1 hu hb hs
  have h2 := rep_h1 hu ht hs'
  have hh := weak_ibp h1 h2 i
  have hsum := (integral_add ((h1.2.2 i).1.integrable_mul h2.2.1)
    (h1.2.1.integrable_mul (h2.2.2 i).1))
  simp only [Pi.mul_apply, hh, neg_add_cancel] at hsum
  refine Eq.trans (chart_integral m a (square_int hu hy) ?_ ?_ ?_).2.symm hsum
  · intro x hx
    exact square_zero (vanish_smul (mt (@hqs x) hx) _)
  · intro y hy'
    simp only [rep_zero hy', zero_mul, add_zero]
  intro x hx
  simp only [rep_eq hx]
  erw [square_factor hD hx i (diff_scalar_on ho hx hb) (diff_scalar_on ho hx ht)]
  ring

/-- Factor a local coefficient as ρ times two smooth cutoffs, using a
second cutoff equal to one on the support of the first. -/
lemma square_component [CompactSpace M] [IsFiniteMeasure m.μ]
    (hu : H1 g m.μ u G) (hD : D.value = volumeDensity g)
    (hb : ScalarOn M (Sobolev.chart a).source b) (hs : tsupport b ⊆ (Sobolev.chart a).source)
    (i : Fin M.dim) :
    (∫ x, squareFlux g u G (b • coordField a i) x ∂m.μ) = 0 := by
  have ho : IsOpen (Sobolev.chart a).source := isOpen_extChartAt_source a
  obtain ⟨K,hK,hbK,hKs⟩ := exists_compact_between (isClosed_tsupport b).isCompact ho hs
  obtain ⟨t,ht,htK,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior M.model
    (n := ⊤) (isClosed_tsupport b) hbK
  let r := rho D a
  let q := fun x => b x * (r x)⁻¹
  have hq : ScalarOn M (Sobolev.chart a).source q := by
    apply hb.mul
    intro x hx
    have hi : ContDiffAt ℝ ∞ (fun y : ℝ => y⁻¹) (r x) :=
      contDiffAt_id.inv (rho_positive D a _ hx).ne'
    exact (hi.comp_contMDiffAt ((rho_smooth D a).contMDiffAt (ho.mem_nhds hx))).contMDiffWithinAt
  have hqs : tsupport q ⊆ (Sobolev.chart a).source :=
    (tsupport_mul_subset_left (g := fun x => (r x)⁻¹)).trans hs
  have hts : tsupport t ⊆ (Sobolev.chart a).source :=
    (closure_minimal (Function.support_subset_iff'.mpr htK) hK.isClosed).trans hKs
  have he : (fun x => rho D a x * q x * t x) = b := by
    funext x
    by_cases hx : x ∈ tsupport b
    · have hp : 0 < r x := rho_positive D _ _ (hs hx)
      rw [ht.self_of_nhdsSet x hx]
      change r x * (b x * (r x)⁻¹) * 1 = _
      field_simp
    simp only [q, image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]
  have H := square_product hu hD hq hqs t.contMDiff.contMDiffOn hts i
  rwa [he] at H

lemma square_sum [CompactSpace M] (hu : H1 g m.μ u G) {ι : Type}
    (s : Finset ι) (W : ι → TangentField M)
    (hw : ∀ i, VectorFieldOn M Set.univ (W i))
    (hz : ∀ i, (∫ x, squareFlux g u G (W i) x ∂m.μ) = 0) :
    VectorFieldOn M Set.univ (∑ i ∈ s, W i) ∧
    (∫ x, squareFlux g u G (∑ i ∈ s, W i) x ∂m.μ) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨(Bundle.contMDiff_zeroSection ℝ (Tangent M)).contMDiffOn, ?_⟩
    have he (x : M) : squareFlux g u G 0 x = 0 := square_zero Filter.EventuallyEq.rfl
    simp only [he, integral_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ⟨(hw i).add_section ih.1, ?_⟩
    let Z := ∑ j ∈ s, W j
    have he (x : M) : divergence g (W i + Z) x = divergence g (W i) x + divergence g Z x := by
      have hd (v : Tangent M x) : leviCivita g (W i + Z) x v =
          leviCivita g (W i) x v + leviCivita g Z x v := by
        simpa only [nabla, extend_self, Z] using nabla_add_right g (diff_extend v)
          (diff_of_smooth isOpen_univ (Set.mem_univ x) (hw i))
          (diff_of_smooth isOpen_univ (Set.mem_univ x) ih.1)
      simp only [divergence, hd, map_add, LinearMap.add_apply, tr_add]
    have he' (x : M) : squareFlux g u G (W i + Z) x =
        squareFlux g u G (W i) x + squareFlux g u G Z x := by
      rw [squareFlux, squareFlux, squareFlux, he, Pi.add_apply, map_add]
      ring
    change (∫ x, squareFlux g u G (W i + Z) x ∂m.μ) = 0
    simp_rw [he']
    rw [integral_add (square_int hu (hw i)) (square_int hu ih.1), hz i, zero_add]
    exact ih.2

lemma square_patch [CompactSpace M] [IsFiniteMeasure m.μ]
    (hu : H1 g m.μ u G) (hD : D.value = volumeDensity g)
    (hb : ScalarOn M Set.univ b) (hs : tsupport b ⊆ (Sobolev.chart a).source)
    (hX : VectorFieldOn M Set.univ X) :
    (∫ x, squareFlux g u G (b • X) x ∂m.μ) = 0 := by
  let q := fun i x => b x * coframe a i x (X x)
  let W := fun i => q i • coordField a i
  have hq (i) : ScalarOn M (Sobolev.chart a).source (q i) :=
    (hb.mono (Set.subset_univ _)).mul
      (coframe_smooth i _ (isOpen_extChartAt_source a) (Set.Subset.refl _) X
        (hX.mono (Set.subset_univ _)))
  have ht (i) : tsupport (q i) ⊆ (Sobolev.chart a).source :=
    (tsupport_mul_subset_left (g := fun x => coframe a i x (X x))).trans hs
  have hw (i) : VectorFieldOn M Set.univ (W i) :=
    smul_patch (hq i) (ht i) (extend_smooth a _)
  have he : b • X = ∑ i, W i := by
    funext x
    simp only [Finset.sum_apply, W, q, Pi.smul_apply', mul_smul, ← Finset.smul_sum]
    by_cases hx : x ∈ tsupport b
    · rw [coframe_span (hs hx)]
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [he]
  exact (square_sum hu Finset.univ W hw (fun i => square_component hu hD (hq i) (ht i) i)).2

theorem invariance : Specs.IndexGeometry.GEO12.Conformal.invariance := by
  apply invariance_of_square
  intro M hM h ν hm u G hu X hX
  have := hM.1
  have hh := finite_volume hm
  obtain ⟨D,hD,m,rfl⟩ := hm
  let U := fun a : M => (Sobolev.chart a).source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun a => isOpen_extChartAt_source a)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  have H : Set.univ ⊆ ⋃ i : s, U i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨h,ht⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,h⟩,ht⟩
  obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate M.model isClosed_univ
    (fun i : s => U i) (fun _ => isOpen_extChartAt_source _) H
  let W : s → TangentField M := fun i => (P i : M → ℝ) • X
  have hw (i) : VectorFieldOn M Set.univ (W i) := (P i).contMDiff.contMDiffOn.smul_section hX
  have he : ∑ i, W i = X := by
    funext x
    have hp := P.sum_eq_one (Set.mem_univ x)
    rw [finsum_eq_sum_of_fintype] at hp
    simp only [W, Finset.sum_apply, Pi.smul_apply', ← Finset.sum_smul, hp, one_smul]
  have hz := (square_sum hu Finset.univ W hw (fun i =>
    square_patch hu hD (P i).contMDiff.contMDiffOn (hP i) hX)).2
  rw [he] at hz
  exact hz
end WeakProduct


/-- Projection away from the north pole in the ambient product coordinates. -/
def project (z : E n × ℝ) : E n := (1 - z.2)⁻¹ • z.1

lemma project_inverse (x : E n) : project (inverseStereo x) = x := by
  simp only [project, inverseStereo, sub_sub_cancel, inv_smul_smul₀ (omega_pos x).ne']

lemma inverse_project (z : E n × ℝ) (hz : ambient z z = 1) (hp : z.2 ≠ 1) :
    inverseStereo (project z) = z := by
  have h : 1 - z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  have H : omega (project z) = 1 - z.2 := by
    unfold omega
    rw [div_eq_iff (denom_pos _).ne']
    simp only [project, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    unfold ambient at hz
    field_simp
    nlinarith
  rw [inverseStereo, H]
  simp only [project, smul_inv_smul₀ h, sub_sub_cancel]

lemma stereo_volume (x : E n) :
    Real.sqrt (Matrix.of (fun i j : Fin n =>
      ambient (fderiv ℝ inverseStereo x (Pi.single i 1))
        (fderiv ℝ inverseStereo x (Pi.single j 1)))).det = omega x ^ n := by
  have he : Matrix.of (fun i j : Fin n =>
      ambient (fderiv ℝ inverseStereo x (Pi.single i 1))
        (fderiv ℝ inverseStereo x (Pi.single j 1))) =
      (omega x ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [stereo_metric, dotProduct_single, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [he, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← pow_mul,
    mul_comm 2 n, pow_mul, Real.sqrt_sq (pow_nonneg (omega_pos x).le _)]

/-- The metric in the change formulas exists for every smooth positive factor. -/
def rescale {M : Manifold} (g : RiemannianMetric M) (v : M → ℝ)
    (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x) : RiemannianMetric M where
  g x := scale M.dim (v x) • g.g x
  symm x y z := congrArg (scale M.dim (v x) * ·) (g.symm x y z)
  positive x y hy := mul_pos (Real.rpow_pos_of_pos (hp x) _) (g.positive x y hy)
  smooth U ho X Y hx hy :=
    ((pow_smooth hv hp (4 / (M.dim - 2 : ℝ))).mono (Set.subset_univ U)).mul
      (g.smooth U ho X Y hx hy)

lemma rescale_change {M : Manifold} (g : RiemannianMetric M) (v : M → ℝ)
    (hv : ScalarOn M Set.univ v) (hp : ∀ x, 0 < v x) :
    Change g (rescale g v hv hp) v := fun _ _ _ => rfl

lemma stereo_nonzero {w : E n → ℝ} (hw : ¬ (w =ᵐ[volume] 0)) :
    ¬ ((w / bubble : E n → ℝ) =ᵐ[volume] 0) := by
  intro hz
  apply hw
  filter_upwards [hz] with x hx
  have hb : 0 < bubble x := Real.rpow_pos_of_pos (omega_pos x) _
  simpa [Pi.div_apply, div_eq_zero_iff, hb.ne'] using hx

end IndexGeometry.GEO12.Conformal
