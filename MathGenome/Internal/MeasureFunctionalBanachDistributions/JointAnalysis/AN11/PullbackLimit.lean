import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackLimit
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackIntegral
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_02
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Batteries.Tactic.OpenPrivate

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace FourierTransform
namespace JointAnalysis.AN11
open Expected (Ambient agreesNear pullbackIntegrand)
open private wave c from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
open private modulated waveGrowth from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_04
open private joint kernel from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.PullbackIntegral
open private scaledIntegral from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MollifierTests
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d m : ℕ} {X : Opens (Space d)} {V : Opens (Space m)}

private def phase (y η : Space m) :=
  Complex.exp (2 * Real.pi * Complex.I * ↑⟪y, η⟫)

private lemma wave_neg (y η : Space m) : wave (-y) η = phase y η := by
  unfold wave phase
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    star_trivial, c, PiLp.neg_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

private abbrev ft (r : WholeTests m ℂ) := 𝓕 (testToSchwartz m ℂ r)

private lemma inversion (v : DistributionSpace ℂ (Ambient m))
    (hv : IsCompact (relativeSupport v)) (r : WholeTests m ℂ) (y : Space m) :
    localConvolution v r y =
      ∫ η, (Expected.compactFourierValue v hv η * ft r η) * phase y η := by
  let ψ := SchwartzMap.smulLeftCLM ℂ (wave (-y)) (ft r)
  have he : schwartzToSmooth m ℂ (𝓕 ψ) = testToSmooth ℂ (translatedKernel r y) := by
    apply Subtype.ext
    funext z
    change 𝓕 ψ z = r (y - z)
    rw [show 𝓕 ψ z = 𝓕 (ft r) (z + -y) from modulated _ _ _,
      show z + -y = -(y - z) by abel]
    change 𝓕⁻ (𝓕 (testToSchwartz m ℂ r)) (y - z) = _
    rw [FourierTransform.fourierInv_fourier_eq]
    rfl
  rw [(Conv.kernelConvolution v r).2.1, ← (compactExtension_spec v hv).1,
    ← he, (fourierInterchange v hv ψ).2]
  apply integral_congr_ae
  filter_upwards with η
  dsimp only [ψ]
  rw [SchwartzMap.smulLeftCLM_apply_apply (waveGrowth (-y)), smul_eq_mul, wave_neg]
  ring

private lemma ft_scaled (ρ : WholeTests m ℂ) {ε : ℝ} (he : 0 < ε) (η : Space m) :
    ft (Mollification.scaledKernel ρ ε) η = ft ρ (ε • η) := by
  change 𝓕 (⇑(Mollification.scaledKernel ρ ε)) η = 𝓕 (⇑ρ) (ε • η)
  rw [Real.fourier_eq', Real.fourier_eq']
  let f := fun z : Space m => Complex.exp (↑(-2 * Real.pi * ⟪z, η⟫ : ℝ) * Complex.I)
  have hs : ⇑(Mollification.scaledKernel ρ ε) = scaledKernel ρ ε := by
    unfold Mollification.scaledKernel
    rw [dite_eq_right he.ne']
    rfl
  rw [hs]
  refine Eq.trans ?_ ((scaledIntegral ρ f he 0).trans ?_)
  · apply integral_congr_ae
    filter_upwards with z
    rw [zero_add, smul_eq_mul, mul_comm]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [zero_add, f, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
    rw [mul_comm]

set_option maxHeartbeats 700000 in
private lemma multiplier_limit (ρ : WholeTests m ℂ) (hi : (∫ z, ρ z) = 1)
    (g : Space m → ℂ) (hg : Integrable g) :
    Tendsto (fun ε : ℝ => ∫ η, g η * ft ρ (ε • η)) (𝓝[>] 0) (𝓝 (∫ η, g η)) := by
  have hz : ft ρ 0 = 1 := by
    change 𝓕 (⇑ρ) 0 = _
    simpa [Real.fourier_eq'] using hi
  refine tendsto_integral_filter_of_dominated_convergence
    (fun η => ‖g η‖ * ∫ z, ‖ρ z‖) ?_ ?_ (hg.norm.mul_const _) ?_
  · exact Eventually.of_forall fun ε => hg.aestronglyMeasurable.mul
      ((ft ρ).continuous.comp ((continuous_const (y := ε)).smul (continuous_id (X := Space m)))).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => Eventually.of_forall fun η => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm (⇑ρ) _) (norm_nonneg _)
  · refine Eventually.of_forall fun η => ?_
    have h : Continuous (fun ε : ℝ => g η * ft ρ (ε • η)) :=
      continuous_const.mul ((ft ρ).continuous.comp (continuous_id.smul (continuous_const (y := η))))
    simpa only [zero_smul, hz, mul_one] using h.continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto

private lemma swap (F : Space d → Space m) (hf : ContDiffOn ℝ ∞ F X)
    (φ : TestSpace ℂ X) (q : Space m → ℂ) (hc : Continuous q) (hi : Integrable q) :
    (∫ x, (∫ η, q η * phase (F x) η) * φ x) =
      ∫ η, q η * ∫ x, phase (F x) η * φ x := by
  let G := fun η x => q η * (phase (F x) η * φ x)
  have hj : Continuous (fun p : Space m × Space d => phase (F p.2) p.1 * φ p.2) := by
    simpa only [kernel, inner_zero_right, sub_zero, phase] using joint hf φ 0
  have hp := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    (μ := volume)
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (hi.mul_prod hp).mono ((hc.comp continuous_fst).mul hj).aestronglyMeasurable ?_
    filter_upwards with p
    have hn : ‖phase (F p.2) p.1‖ = 1 := by
      simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    simp only [Function.uncurry, G, norm_mul, hn, one_mul, le_refl]
  calc
    _ = ∫ x, ∫ η, G η x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_mul_const]
      simp only [G, mul_assoc]
    _ = ∫ η, ∫ x, G η x := (integral_integral_swap hG).symm
    _ = _ := by simp only [G, integral_const_mul]

private lemma cutoff_agrees (u : DistributionSpace ℂ V) (a : TestSpace ℂ V)
    {S : Set (Space m)} (ha : ∀ y ∈ S, ∀ᶠ z in 𝓝 y, a z = 1) :
    agreesNear u (localize u a) S := by
  let W : Opens (Space m) := ⟨interior {z | a z = 1}, isOpen_interior⟩
  have hw : ∀ z ∈ W, a z = 1 := fun z hz => show z ∈ {t | a t = 1} from interior_subset hz
  refine ⟨W, fun y hy => mem_interior_iff_mem_nhds.mpr (ha y hy), ?_, ?_⟩
  · intro y hy
    exact a.tsupport_subset (subset_tsupport _ (show a y ≠ 0 by rw [hw y hy]; exact one_ne_zero))
  · intro ψ hψ θ hθ
    change Expected.localizeValue u a ψ = _
    rw [(localize_spec u a).2]
    apply congrArg u
    apply TestFunction.ext
    intro z
    change ψ z * a z = θ z
    rw [hθ]
    by_cases hz : z ∈ tsupport ψ
    · rw [hw z (hψ hz), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

lemma smoothing_agrees (u : DistributionSpace ℂ V)
    (v w : DistributionSpace ℂ (Ambient m)) {S : Set (Space m)} (hs : IsCompact S)
    (hv : agreesNear u v S) (hw : agreesNear u w S) (ρ : WholeTests m ℂ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ S,
      localConvolution v (Mollification.scaledKernel ρ ε) y =
      localConvolution w (Mollification.scaledKernel ρ ε) y := by
  obtain ⟨A,hA,hAV,hv⟩ := hv
  obtain ⟨B,hB,_,hw⟩ := hw
  filter_upwards [Mollification.eventuallyAdmissible m ℂ (A ⊓ B) ρ ⟨S,hs⟩
    (fun _ hy => ⟨hA hy,hB hy⟩)] with ε he
  obtain ⟨U,hU,hdom⟩ := he
  intro y hy
  let r := Mollification.scaledKernel ρ ε
  let ψ := translatedKernel r y
  have hp : tsupport ψ ⊆ (↑(A ⊓ B) : Set (Space m)) :=
    (convolutionTest r y (hdom (hU hy))).tsupport_subset
  let θ : TestSpace ℂ V := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, fun _ hz => hAV (hp hz).1⟩
  rw [(Conv.kernelConvolution v r).2.1, (Conv.kernelConvolution w r).2.1]
  exact (hv ψ (fun _ hz => (hp hz).1) θ (fun _ => rfl)).trans
    (hw ψ (fun _ hz => (hp hz).2) θ (fun _ => rfl)).symm

set_option maxHeartbeats 900000 in
theorem pullbackLimit : Expected.pullbackLimit := by
  intro d m X V F u a φ hf ha hg v _ hv ρ hi
  have hs : IsCompact (F '' tsupport φ) :=
    (show IsCompact (tsupport φ) from φ.hasCompactSupport).image_of_continuousOn
      (hf.continuousOn.mono φ.tsupport_subset)
  obtain ⟨hc,heq⟩ := localizedFourier_spec u a
  let w := localize u a
  let p := Expected.compactFourierValue w hc
  have ep : Expected.localizedFourierValue u a = p := heq
  obtain ⟨_,_,_,_,hp,_⟩ := compactFourierRepresentation w hc
  apply (multiplier_limit ρ hi _ hg).congr'
  filter_upwards [self_mem_nhdsWithin, smoothing_agrees u v w hs hv
    (cutoff_agrees u a ha) ρ] with ε hε he
  have he' : 0 < ε := hε
  let r := Mollification.scaledKernel ρ ε
  let q := fun η => p η * ft r η
  have hq : Integrable q := (fourierInterchange w hc (ft r)).1
  have hqc : Continuous q := hp.continuous.mul (ft r).continuous
  calc
    _ = ∫ η, q η * ∫ x, phase (F x) η * φ x := by
      apply integral_congr_ae
      filter_upwards with η
      unfold pullbackIntegrand
      rw [ep]
      dsimp only [q, r, phase]
      rw [ft_scaled ρ he']
      ring
    _ = _ := by
      rw [← swap F hf φ q hqc hq]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport φ
      · rw [he (F x) ⟨x,hx,rfl⟩, inversion w hc]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

theorem pullbackOverlap : Expected.pullbackOverlap := by
  intro d m X V F u a b φ hf ha hb hga hgb
  let β : ContDiffBump (0 : Space m) := ⟨1, 2, by norm_num, by norm_num⟩
  let r : RealKernel m := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed,
    Set.subset_univ _⟩
  have hi : (∫ z, complexKernel r z) = 1 := by
    change (∫ z, (↑(β.normed volume z) : ℂ)) = 1
    rw [integral_complex_ofReal, β.integral_normed, Complex.ofReal_one]
  have hv := cutoff_agrees u a ha
  exact tendsto_nhds_unique
    (pullbackLimit F u a φ hf ha hga _ (localize_spec u a).1 hv _ hi)
    (pullbackLimit F u b φ hf hb hgb _ (localize_spec u a).1 hv _ hi)

/-- Compatibility of the two distributions supplied by pullbackIntegral. -/
theorem pullback_restrict_eq {Y : Opens (Space d)} (F : Space d → Space m)
    (u : DistributionSpace ℂ V) (a b : TestSpace ℂ V)
    (w : DistributionSpace ℂ X) (z : DistributionSpace ℂ Y)
    (hf : ContDiffOn ℝ ∞ F X)
    (ha : ∀ x ∈ X, ∀ᶠ y in 𝓝 (F x), a y = 1)
    (hb : ∀ x ∈ Y, ∀ᶠ y in 𝓝 (F x), b y = 1)
    (hw : ∀ φ : TestSpace ℂ X, Integrable (pullbackIntegrand F u a φ) ∧
      w φ = ∫ η, pullbackIntegrand F u a φ η)
    (hz : ∀ φ : TestSpace ℂ Y, Integrable (pullbackIntegrand F u b φ) ∧
      z φ = ∫ η, pullbackIntegrand F u b φ η) :
    restrictDistribution (V := X ⊓ Y) inf_le_left w = restrictDistribution inf_le_right z := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨hi,he⟩ := hw (zeroExtension ℂ inf_le_left φ)
  obtain ⟨hj,hj'⟩ := hz (zeroExtension ℂ inf_le_right φ)
  refine he.trans (Eq.trans ?_ hj'.symm)
  have hext {A : Opens (Space d)} (h : X ⊓ Y ≤ A) (r : TestSpace ℂ V) :
      pullbackIntegrand F u r (zeroExtension ℂ h φ) = pullbackIntegrand F u r φ := by
    funext η
    simp [pullbackIntegrand, zeroExtension, TestFunction.monoCLM_apply, h]
  rw [hext, hext]
  rw [hext] at hi hj
  refine pullbackOverlap F u a b φ (hf.mono (fun _ h => h.1)) ?_ ?_ hi hj
  · rintro _ ⟨x,hx,rfl⟩
    exact ha x (φ.tsupport_subset hx).1
  · rintro _ ⟨x,hx,rfl⟩
    exact hb x (φ.tsupport_subset hx).2

end JointAnalysis.AN11
