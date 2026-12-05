import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingTestLimits
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.FormData
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option maxHeartbeats 600000

open Filter Function MeasureTheory Set FourierTransform TopologicalSpace
open scoped Topology Convolution SchwartzMap ContDiff BoundedContinuousFunction

namespace FourierAN06.Testing.Reproducing

open Specs.FourierAN06.Testing.Reproducing

open private integral_scale_pair integral_norm_scale smooth_iterated_slice
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

variable {d : ℕ}

theorem exists_laplacian_resolution : LaplacianResolutionStatement := by
  intro d hd
  obtain ⟨b, hb⟩ := exists_radial_bump d hd
  obtain ⟨c, Φ, hc, _, h, _⟩ := exists_laplacian_pair d hd 1 one_pos b hb
  exact ⟨b, Φ, c, hb, hc, h, reproduce_L2_window d h, square_identity_L2 d hd _ h.normalized⟩

private theorem smooth_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E × Space d → ℂ} (hJ : ContDiff ℝ ∞ J) {K : Set (Space d)}
    (hK : IsCompact K) (hz : ∀ p y, y ∉ K → J (p, y) = 0) :
    ContDiff ℝ ∞ (fun p => ∫ y, J (p, y)) := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  have h := contDiffOn_convolution_right_with_param (μ := volume) L
    (f := fun _ : Space d => (1 : ℂ)) (g := fun p y => J (p, y)) isOpen_univ hK
    (fun p y _ hy => hz p y hy) (locallyIntegrable_const 1) hJ.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h
  have h' := h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Space d))))
  change ContDiff ℝ ∞ (fun p => ∫ y, (1 : ℂ) * J (p, (0 : Space d) - y)) at h'
  simp only [one_mul, zero_sub] at h'
  convert h' using 1
  funext p
  exact (integral_neg_eq_self (fun y => J (p, y)) volume).symm

private theorem support_in_ball {f : Space d → ℂ} (h : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport f ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall (0 : Space d)
  exact ⟨max R 0, le_max_right _ _, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩

private def approximation (H : Kernel d) (f : Test d) (p : Space d × ℝ) : ℂ :=
  ∫ y, H y * f (p.1 - p.2 • y)

private theorem approximation_smooth (H : Kernel d) (hH : HasCompactSupport H) (f : Test d) :
    ContDiff ℝ ∞ (approximation H f) := by
  have h₁ := H.smooth'.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : (Space d × ℝ) × Space d → Space d))
  have h₂ : ContDiff ℝ ∞ (fun p : (Space d × ℝ) × Space d => f (p.1.1 - p.1.2 • p.2)) :=
    f.contDiff.comp ((contDiff_fst.comp contDiff_fst).sub
      ((contDiff_snd.comp contDiff_fst).smul contDiff_snd))
  exact smooth_integral (h₁.mul h₂) hH (fun p y hy => by
    change H y * f (p.1 - p.2 • y) = 0
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])

private theorem approximation_support (H : Kernel d) (f : Test d) {R S : ℝ}
    (hH : tsupport H ⊆ Metric.closedBall 0 R)
    (hf : tsupport (f : Space d → ℂ) ⊆ Metric.closedBall 0 S) (t : ℝ) :
    tsupport (fun x => approximation H f (x, t)) ⊆ Metric.closedBall 0 (S + ‖t‖ * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra! hx'
  apply hx
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun y => by
    change H y * f (x - t • y) = 0
    by_cases hy : y ∈ tsupport H
    · have hy' : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hH hy
      have hn : x - t • y ∉ tsupport (f : Space d → ℂ) := by
        intro h
        have h' : ‖x - t • y‖ ≤ S := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hf h
        apply hx'
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖x‖ = ‖x - t • y + t • y‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - t • y‖ + ‖t • y‖ := norm_add_le _ _
          _ ≤ S + ‖t‖ * R := by rw [norm_smul]; gcongr
      rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

private def approximateTest (H : Kernel d) (hH : HasCompactSupport H)
    (t : ℝ) (f : Test d) : Test d := by
  refine ⟨fun x => approximation H f (x, t),
    (approximation_smooth H hH f).comp (contDiff_id.prodMk contDiff_const), ?_, subset_univ _⟩
  obtain ⟨R, _, hR⟩ := support_in_ball hH
  obtain ⟨S, _, hS⟩ := support_in_ball f.hasCompactSupport
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (approximation_support H f hR hS t)

private theorem approximateTest_apply (H : Kernel d) (hH : HasCompactSupport H)
    {t : ℝ} (ht : 0 < t) (f : Test d) (x : Space d) :
    approximateTest H hH t f x = convolution (scale H t) f x :=
  (integral_scale_pair H ht fun y => f (x - y)).symm

/-- A jointly smooth family with support in a common compact set converges in the
test topology if its parameter converges. -/
private theorem tendsto_test_of_joint_smooth {X : Type*} {l : Filter X} {s : X → ℝ}
    {s₀ : ℝ} (hs : Tendsto s l (𝓝 s₀)) {G : Space d × ℝ → ℂ}
    (hG : ContDiff ℝ ∞ G) {F : X → Test d} {F₀ : Test d}
    (hF : ∀ᶠ i in l, ∀ x, F i x = G (x, s i))
    (h₀ : ∀ x, F₀ x = G (x, s₀)) {K : Compacts (Space d)}
    (hK : ∀ᶠ i in l, tsupport (F i : Space d → ℂ) ⊆ K)
    (hK₀ : tsupport (F₀ : Space d → ℂ) ⊆ K) :
    Tendsto F l (𝓝 F₀) := by
  let lift : ∀ f : Test d, tsupport (f : Space d → ℂ) ⊆ K →
      ContDiffMapSupportedIn (Space d) ℂ ⊤ K :=
    fun f hf => ⟨f, f.contDiff, fun _ hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))⟩
  classical
  let u : X → ContDiffMapSupportedIn (Space d) ℂ ⊤ K :=
    fun i => if h : tsupport (F i : Space d → ℂ) ⊆ K then lift (F i) h else 0
  let u₀ := lift F₀ hK₀
  have hu : Tendsto u l (𝓝 u₀) := by
    rw [(ContDiffMapSupportedIn.withSeminorms ℝ (Space d) ℂ ⊤ K).tendsto_nhds]
    intro n ε hε
    let D := fun p : Space d × ℝ =>
      iteratedFDeriv ℝ n (fun x => G (x, p.2)) p.1
    have hD : Continuous D := (smooth_iterated_slice hG n).continuous
    let V := {p : Space d × ℝ | ‖D p - D (p.1, s₀)‖ < ε / 2}
    have hV : IsOpen V :=
      isOpen_lt ((hD.sub (hD.comp (continuous_fst.prodMk continuous_const))).norm) continuous_const
    have hsub : (K : Set (Space d)) ×ˢ {s₀} ⊆ V := by
      rintro ⟨x, t⟩ ⟨_, ht⟩
      simp only [mem_singleton_iff] at ht
      simpa [V, ht] using half_pos hε
    obtain ⟨U, W, _, hWo, hKU, hsW, hUW⟩ :=
      generalized_tube_lemma K.isCompact isCompact_singleton hV hsub
    filter_upwards [hF, hK, hs.eventually (hWo.mem_nhds (hsW (mem_singleton s₀)))]
      with i hi hk hw
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (half_pos hε).le n _).2
    intro x hx
    have hD' : ‖D (x, s i) - D (x, s₀)‖ < ε / 2 := hUW ⟨hKU hx, hw⟩
    have hei : ((u i : ContDiffMapSupportedIn (Space d) ℂ ⊤ K) : Space d → ℂ) =
        fun x => G (x, s i) := by
      simp only [u, dite_eq_left hk]
      exact funext hi
    have he₀ : (u₀ : Space d → ℂ) = fun x => G (x, s₀) := funext h₀
    rw [FunLike.coe_sub]
    change ‖iteratedFDeriv ℝ n (fun z => u i z - u₀ z) x‖ ≤ _
    rw [fun_iteratedFDeriv_sub_apply
      ((u i).contDiff.of_le (by simp)).contDiffAt (u₀.contDiff.of_le (by simp)).contDiffAt,
      hei, he₀]
    exact hD'.le
  have hv := (TestFunction.continuous_ofSupportedIn (F := ℂ) (n := ⊤)
    (Ω := (⊤ : TopologicalSpace.Opens (Space d))) (K := K) (subset_univ _)).tendsto u₀
  apply (hv.comp hu).congr'
  filter_upwards [hK] with i hi
  simp only [Function.comp_apply, u, dite_eq_left hi]
  rfl

private theorem approximateTest_tendsto (H : Kernel d) (hH : HasCompactSupport H)
    (hm : ∫ y, H y = 1) (f : Test d) :
    Tendsto (fun t => approximateTest H hH t f) (𝓝[>] 0) (𝓝 f) := by
  obtain ⟨R, hR₀, hR⟩ := support_in_ball hH
  obtain ⟨S, _, hS⟩ := support_in_ball f.hasCompactSupport
  let K : Compacts (Space d) := ⟨Metric.closedBall 0 (S + R), isCompact_closedBall _ _⟩
  apply tendsto_test_of_joint_smooth (s := id) (s₀ := 0) (K := K)
    (tendsto_id.mono_left nhdsWithin_le_nhds) (approximation_smooth H hH f) (Eventually.of_forall fun _ _ => rfl)
  · intro x
    change _ = ∫ y, H y * f (x - (0 : ℝ) • y)
    simp [integral_mul_const, hm]
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from one_pos)),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : t < 1) (ht₀ : 0 < t)
    apply (approximation_support H f hR hS t).trans
    apply Metric.closedBall_subset_closedBall
    rw [Real.norm_of_nonneg ht₀.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) hR₀]
  · exact hS.trans (Metric.closedBall_subset_closedBall (by linarith))

private theorem kernelConvolution_assoc (A B C : Kernel d) :
    kernelConvolution (kernelConvolution A B) C = kernelConvolution A (kernelConvolution B C) := by
  apply (fourierEquiv ℂ (Kernel d)).injective
  change 𝓕 (kernelConvolution (kernelConvolution A B) C) =
    𝓕 (kernelConvolution A (kernelConvolution B C))
  ext1 x
  simp only [kernelConvolution, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply]
  exact mul_assoc _ _ _

private theorem reproduce_test_window {ψ Φ : Kernel d} (h : IsReproducingPair ψ Φ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (f : Test d) (x : Space d) :
    IntegrableOn (fun t => convolution (scale ψ t) (convolution (scale ψ t) f) x)
      (Ioc a b) scaleMeasure ∧
    (approximateTest Φ h.compactSupport a f - approximateTest Φ h.compactSupport b f) x =
      ∫ t in Ioc a b, convolution (scale ψ t) (convolution (scale ψ t) f) x ∂scaleMeasure := by
  let F := f.hasCompactSupport.toSchwartzMap f.contDiff
  let M : Kernel d →L[ℂ] Kernel d := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ).flip F
  have hM (H : Kernel d) : M H = kernelConvolution H F := rfl
  let E := BoundedContinuousFunction.evalCLM ℂ x ∘L
    SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Space d) ℂ
  let L := (E ∘L M).restrictScalars ℝ
  have hL (H : Kernel d) : L H = convolution H f x := by
    change M H x = _
    rw [hM, kernelConvolution_apply]
    rfl
  have hQ (t : ℝ) (ht : t ∈ Ioc a b) :
      L (dilateKernel (kernelConvolution ψ ψ) t) =
        convolution (scale ψ t) (convolution (scale ψ t) f) x := by
    have ht₀ := ha.trans ht.1
    let A := dilate ψ ht₀.ne'
    have hscale : dilateKernel (kernelConvolution ψ ψ) t = kernelConvolution A A := by
      ext1 y
      rw [dilateKernel_apply _ ht₀.ne', kernelConvolution_apply, ← convolution_scale ψ ψ ht₀]
      rfl
    rw [hscale]
    change M (kernelConvolution A A) x = _
    rw [hM, kernelConvolution_assoc, kernelConvolution_apply]
    have hinner : (kernelConvolution A F : Space d → ℂ) = convolution (scale ψ t) f :=
      funext (kernelConvolution_apply A F)
    rw [hinner]
    rfl
  obtain ⟨hi, he⟩ := reproduce_schwartz_window h ha hab L
  refine ⟨hi.congr_fun hQ measurableSet_Ioc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioc hQ, he, L.map_sub, hL, hL,
    sub_apply, approximateTest_apply _ _ ha, approximateTest_apply _ _ (ha.trans hab)]
  rfl

private def cutTest (χ : ContDiffBump (0 : Space d)) (f : Test d) : Test d where
  toFun x := χ x • f x
  contDiff' := χ.contDiff.smul f.contDiff
  hasCompactSupport' := HasCompactSupport.smul_left
    (f := (χ : Space d → ℝ)) (f' := (f : Space d → ℂ)) f.hasCompactSupport
  tsupport_subset' := subset_univ _

private theorem cutTest_support (χ : ContDiffBump (0 : Space d)) (f : Test d) :
    tsupport (cutTest χ f : Space d → ℂ) ⊆ Metric.closedBall 0 χ.rOut := by
  rw [← χ.tsupport_eq]
  exact closure_mono (fun x hx hχ => hx (show χ x • f x = 0 from by rw [hχ, zero_smul]))

private theorem farTest_support (χ : ContDiffBump (0 : Space d)) (f : Test d) :
    tsupport ((f - cutTest χ f : Test d) : Space d → ℂ) ⊆ (Metric.ball 0 χ.rIn)ᶜ := by
  apply closure_minimal _ Metric.isOpen_ball.isClosed_compl
  intro x hx hi
  apply hx
  change f x - χ x • f x = 0
  rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hi), one_smul, sub_self]

private theorem tendsto_cutTest_large (H : Kernel d) (hH : HasCompactSupport H) (hd : 0 < d)
    (χ : ContDiffBump (0 : Space d)) (f : Test d) :
    Tendsto (fun t => cutTest χ (approximateTest H hH t f)) atTop (𝓝 0) := by
  let J := fun p : Space d × ℝ => ∫ y, H (p.2 • (p.1 - y)) * f y
  have hJ : ContDiff ℝ ∞ J := by
    have h₁ : ContDiff ℝ ∞ (fun p : (Space d × ℝ) × Space d =>
        H (p.1.2 • (p.1.1 - p.2))) :=
      H.smooth'.comp ((contDiff_snd.comp contDiff_fst).smul
        ((contDiff_fst.comp contDiff_fst).sub contDiff_snd))
    have h₂ := f.contDiff.comp (contDiff_snd : ContDiff ℝ ∞
      (Prod.snd : (Space d × ℝ) × Space d → Space d))
    exact smooth_integral (h₁.mul h₂) f.hasCompactSupport (fun p y hy => by
      change H (p.2 • (p.1 - y)) * f y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero])
  let G := fun p : Space d × ℝ => χ p.1 • (p.2 ^ d • J p)
  have hG : ContDiff ℝ ∞ G :=
    (χ.contDiff.comp contDiff_fst).smul ((contDiff_snd.pow d).smul hJ)
  let K : Compacts (Space d) := ⟨Metric.closedBall 0 χ.rOut, isCompact_closedBall _ _⟩
  apply tendsto_test_of_joint_smooth (K := K) tendsto_inv_atTop_zero hG
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht x
    change χ x • approximateTest H hH t f x = _
    congr 1
    rw [approximateTest_apply _ _ ht]
    change convolution (scale H t) f x = (t⁻¹) ^ d • ∫ y, H (t⁻¹ • (x - y)) * f y
    rw [inv_pow, ← integral_smul]
    rw [convolution, convolution_mul_swap]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => smul_mul_assoc (t ^ d)⁻¹ (H (t⁻¹ • (x - y))) (f y)
  · intro x
    simp [G, zero_pow hd.ne']
  · exact Eventually.of_forall (fun t => cutTest_support χ _)
  · simp

private def integralNorm (f : Space d → ℂ) : ℝ := ∫ x, ‖f x‖

private theorem test_integrable (f : Test d) : Integrable (f : Space d → ℂ) :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

private theorem integralNorm_nonneg (f : Space d → ℂ) : 0 ≤ integralNorm f :=
  integral_nonneg (fun _ => norm_nonneg _)

private theorem integralNorm_approximateTest (H : Kernel d) (hH : HasCompactSupport H)
    {t : ℝ} (ht : 0 < t) (f : Test d) :
    integralNorm (approximateTest H hH t f) ≤ integralNorm H * integralNorm f := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let A := dilate H ht.ne'
  have hi : Integrable (fun x => ‖scale H t x‖) := A.integrable.norm
  have hj : Integrable (fun x => ‖f x‖) := (test_integrable f).norm
  calc
    _ ≤ ∫ x, ((fun y => ‖scale H t y‖) ⋆[L] (fun y => ‖f y‖)) x := by
      apply integral_mono (test_integrable (approximateTest H hH t f)).norm
        (hi.integrable_convolution L hj)
      intro x
      change ‖approximateTest H hH t f x‖ ≤ _
      rw [approximateTest_apply _ _ ht]
      change ‖∫ y, scale H t y * f (x - y)‖ ≤ ∫ y, ‖scale H t y‖ * ‖f (x - y)‖
      simpa only [norm_mul] using norm_integral_le_integral_norm (fun y => scale H t y * f (x - y))
    _ = _ := by
      rw [integral_convolution L hi hj, integral_norm_scale H ht]
      rfl

private theorem integralNorm_farTest (χ : ContDiffBump (0 : Space d)) (f : Test d) :
    integralNorm (f - cutTest χ f : Test d) ≤ integralNorm f := by
  apply integral_mono (test_integrable (f - cutTest χ f)).norm (test_integrable f).norm
  intro x
  change ‖f x - χ x • f x‖ ≤ ‖f x‖
  rw [show f x - χ x • f x = (1 - χ x) • f x by rw [sub_smul, one_smul], norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr χ.le_one)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [χ.nonneg' x])

private theorem norm_pairing_of_dist (T : StandardKernelForm d) {f g : Test d}
    {R : ℝ} (hR : 0 < R)
    (hsep : ∀ x ∈ tsupport (g : Space d → ℂ), ∀ y ∈ tsupport (f : Space d → ℂ),
      R ≤ ‖x - y‖) :
    ‖T f g‖ ≤ ((T.kernelConstant : ℝ) / R ^ d) * integralNorm f * integralNorm g := by
  let C := (T.kernelConstant : ℝ) / R ^ d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdisj : SeparatedSupports f g := by
    apply Set.disjoint_left.mpr
    intro x hf hg
    have hx := hsep x hg x hf
    simp only [sub_self, norm_zero] at hx
    exact (hR.not_ge hx).elim
  rw [T.representation f g hdisj]
  change ‖∫ x, ∫ y, T.kernel x y * f y * star (g x)‖ ≤ _
  refine (norm_integral_le_of_norm_le (g := fun x => (C * integralNorm f) * ‖g x‖)
    ((test_integrable g).norm.const_mul _) ?_).trans_eq ?_
  · exact Eventually.of_forall fun x => by
      refine (norm_integral_le_of_norm_le (g := fun y => (C * ‖g x‖) * ‖f y‖)
        ((test_integrable f).norm.const_mul _) ?_).trans_eq ?_
      · exact Eventually.of_forall fun y => by
          by_cases hx : x ∈ tsupport (g : Space d → ℂ)
          · by_cases hy : y ∈ tsupport (f : Space d → ℂ)
            · have hxy := hsep x hx y hy
              have hxne : x ≠ y := by
                intro he
                subst y
                exact hR.not_ge (by simpa using hxy)
              have hK : ‖T.kernel x y‖ ≤ C := (T.size x y hxne).trans
                (div_le_div_of_nonneg_left (by positivity) (pow_pos hR _) (pow_le_pow_left₀ hR.le hxy _))
              simp only [norm_mul, norm_star]
              calc
                _ ≤ C * ‖f y‖ * ‖g x‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) (norm_nonneg _)
                _ = _ := by ring
            · simp [image_eq_zero_of_notMem_tsupport hy]
          · simp [image_eq_zero_of_notMem_tsupport hx]
      · rw [integral_const_mul]
        change C * ‖g x‖ * integralNorm f = _
        ring
  · rw [integral_const_mul]
    rfl

private theorem approximateTest_large (T : StandardKernelForm d) (H : Kernel d)
    (hH : HasCompactSupport H) (f g : Test d) :
    Tendsto (fun t => T (approximateTest H hH t f) g) atTop (𝓝 0) ∧
    Tendsto (fun t => T g (approximateTest H hH t f)) atTop (𝓝 0) := by
  let A := integralNorm H * integralNorm f
  let B := integralNorm g
  obtain ⟨S, hS₀, hS⟩ := support_in_ball g.hasCompactSupport
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, 0 < R ∧ ((T.kernelConstant : ℝ) / R ^ d) * A * B < ε := by
    have hl : Tendsto (fun R : ℝ => ((T.kernelConstant : ℝ) / R ^ d) * A * B) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop (α := ℝ) T.dimension_pos.ne')
      simpa only [zero_mul] using
        ((tendsto_const_nhds (x := (T.kernelConstant : ℝ)).div_atTop hpow).mul_const A).mul_const B
    exact ((eventually_gt_atTop (0 : ℝ)).and (hl.eventually (Iio_mem_nhds hε))).exists
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ t : ℝ in atTop,
        ‖T (approximateTest H hH t f) g‖ < ε ∧ ‖T g (approximateTest H hH t f)‖ < ε := by
    obtain ⟨R, hR, hRε⟩ := hsmall (ε / 2) (half_pos hε)
    let χ : ContDiffBump (0 : Space d) := ⟨S + R, S + R + 1, by linarith, by linarith⟩
    let u := fun t => approximateTest H hH t f
    let v := fun t => cutTest χ (u t)
    have hv := tendsto_cutTest_large H hH T.dimension_pos χ f
    have hleft := (T.toTestForm.continuous_left g).continuousAt.tendsto.comp hv
    have hright := (T.toTestForm.continuous_right g).continuousAt.tendsto.comp hv
    have hz₁ : T.toTestForm 0 g = 0 := by
      have h := T.toTestForm.add_left 0 0 g
      simpa using h
    have hz₂ : T.toTestForm g 0 = 0 := by
      have h := T.toTestForm.add_right g 0 0
      simpa using h
    rw [hz₁] at hleft
    rw [hz₂] at hright
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hleft.norm.eventually (Iio_mem_nhds (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε)),
      hright.norm.eventually (Iio_mem_nhds (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε))]
      with t ht hl hr
    let w := u t - v t
    have hsplit : u t = v t + w := by dsimp [w]; abel
    have hsep (x : Space d) (hx : x ∈ tsupport (g : Space d → ℂ))
        (y : Space d) (hy : y ∈ tsupport (w : Space d → ℂ)) : R ≤ ‖x - y‖ := by
      have hx' : ‖x‖ ≤ S := by simpa [Metric.mem_closedBall, dist_zero_right] using hS hx
      have hy' : S + R ≤ ‖y‖ := by
        simpa [χ, Metric.mem_ball, dist_zero_right, not_lt] using farTest_support χ (u t) hy
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc
          ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      linarith
    have hgn := integralNorm_nonneg (g : Space d → ℂ)
    have hw : integralNorm w ≤ A :=
      (integralNorm_farTest χ (u t)).trans (integralNorm_approximateTest H hH ht f)
    have ht₁ := norm_pairing_of_dist T hR hsep
    have ht₂ := norm_pairing_of_dist T hR (f := g) (g := w) (fun y hy x hx => by
      rw [norm_sub_rev]; exact hsep x hx y hy)
    have hb₁ : ‖T w g‖ < ε / 2 := ht₁.trans_lt <| lt_of_le_of_lt
      (by gcongr) hRε
    have hb₂ : ‖T g w‖ < ε / 2 := ht₂.trans_lt <| lt_of_le_of_lt
      (calc
        _ ≤ ((T.kernelConstant : ℝ) / R ^ d) * integralNorm g * A := by gcongr
        _ = ((T.kernelConstant : ℝ) / R ^ d) * A * B := by dsimp [B]; ring) hRε
    change ‖T (v t) g‖ < ε / 2 at hl
    change ‖T g (v t)‖ < ε / 2 at hr
    change ‖T (u t) g‖ < ε ∧ ‖T g (u t)‖ < ε
    rw [hsplit]
    rw [T.toTestForm.add_left, T.toTestForm.add_right]
    exact ⟨(norm_add_le _ _).trans_lt (by linarith),
      (norm_add_le _ _).trans_lt (by linarith)⟩
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
      (Metric.tendsto_nhds.mpr fun ε hε => (hbound ε hε).mono fun _ h => by
        simpa only [Real.dist_eq, sub_zero, abs_norm] using h.1),
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (Metric.tendsto_nhds.mpr fun ε hε => (hbound ε hε).mono fun _ h => by
        simpa only [Real.dist_eq, sub_zero, abs_norm] using h.2)⟩

theorem reproduce_test_limits : TestLimitsStatement := by
  intro d ψ Φ h
  let P := approximateTest Φ h.compactSupport
  have hsmall (f : Test d) : Tendsto (fun t => P t f) (𝓝[>] 0) (𝓝 f) :=
    approximateTest_tendsto Φ h.compactSupport h.mass_one f
  refine ⟨P, fun _ ht => approximateTest_apply _ _ ht,
    fun _ _ ha hab => reproduce_test_window h ha hab, hsmall, ?_⟩
  intro T _ f g
  have hg := T.toTestForm.continuous_left g
  have hf := T.toTestForm.continuous_right f
  refine ⟨fun b _ => ⟨hg.continuousAt.tendsto.comp ((hsmall f).sub_const (P b f)),
    hf.continuousAt.tendsto.comp ((hsmall g).sub_const (P b g))⟩, ?_, ?_⟩
  · have he (b : ℝ) : T (f - P b f) g = T f g - T (P b f) g := by
      apply eq_sub_of_add_eq
      change T.toTestForm (f - P b f) g + T.toTestForm (P b f) g = _
      rw [← T.toTestForm.add_left, sub_add_cancel]
    simp_rw [he]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (approximateTest_large T Φ h.compactSupport f g).1
  · have he (b : ℝ) : T f (g - P b g) = T f g - T f (P b g) := by
      apply eq_sub_of_add_eq
      change T.toTestForm f (g - P b g) + T.toTestForm f (P b g) = _
      rw [← T.toTestForm.add_right, sub_add_cancel]
    simp_rw [he]
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (approximateTest_large T Φ h.compactSupport g f).2

end FourierAN06.Testing.Reproducing
