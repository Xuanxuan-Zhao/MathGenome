import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.ApproximateRecovery
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.ScaledRecovery
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.TranslationContinuity
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology
open AN06.Fourier (Euclidean)

namespace AN06.Convolution

open private exists_support_subset_ball scaledKernel_integral
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.ScaledRecovery

private theorem scaledRecoveryContinuous {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {k f : Euclidean d → 𝕜} (hk : Integrable k volume) (hcompact : HasCompactSupport k)
    (hmass : (∫ y, k y ∂volume) = 1) (hf : Continuous f) :
    (∀ ε > 0, ∀ x, convolutionExistsAt (scaledKernel k ε) f x) ∧
      TendstoLocallyUniformly (fun ε => convolution (scaledKernel k ε) f) f (𝓝[>] 0) := by
  have hi (ε : ℝ) (x : Euclidean d) : Integrable (fun y => k y * f (x - ε • y)) volume := by
    have hc : Continuous (fun y => f (x - ε • y)) :=
      hf.comp (continuous_const.sub (continuous_const_smul ε))
    apply (integrableOn_iff_integrable_of_support_subset
      (show support (fun y => k y * f (x - ε • y)) ⊆ tsupport k from
        fun y hy => subset_tsupport k (left_ne_zero_of_mul (mem_support.mp hy)))).mp
    exact hk.integrableOn.mul_continuousOn hc.continuousOn hcompact
  have hrescale (ε : ℝ) (hε : 0 < ε) (x : Euclidean d) :
      (fun y => scaledKernel k ε y * f (x - y)) =
        scaledKernel (fun y => k y * f (x - ε • y)) ε := by
    funext y
    change ((ε ^ d)⁻¹ : ℝ) • k (ε⁻¹ • y) * f (x - y) =
      ((ε ^ d)⁻¹ : ℝ) • (k (ε⁻¹ • y) * f (x - ε • (ε⁻¹ • y)))
    rw [smul_inv_smul₀ hε.ne', smul_mul_assoc]
  constructor
  · intro ε hε x
    change Integrable (fun y => scaledKernel k ε y * f (x - y)) volume
    rw [hrescale ε hε x]
    exact ((hi ε x).comp_smul (inv_ne_zero hε.ne')).smul ((ε ^ d)⁻¹ : ℝ)
  · obtain ⟨R, hR, hs⟩ := exists_support_subset_ball hcompact
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro η hη
    let A := ∫ y, ‖k y‖ ∂volume
    let a := η / (A + 1)
    have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
    have ha : 0 < a := div_pos hη (by positivity)
    obtain ⟨r, hr, hmod⟩ := Metric.mem_uniformity_dist.mp
      (hK.uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt)
        (Metric.dist_mem_uniformity ha))
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r / R :=
      (eventually_lt_nhds (div_pos hr hR)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hsmall x hx
    have hεpos : 0 < ε := hε
    have herror : convolution (scaledKernel k ε) f x - f x =
        ∫ y, k y * (f (x - ε • y) - f x) ∂volume := by
      change (∫ y, scaledKernel k ε y * f (x - y) ∂volume) - f x = _
      rw [hrescale ε hεpos x, scaledKernel_integral hεpos]
      simp_rw [mul_sub]
      rw [integral_sub (hi ε x) (hk.mul_const _), integral_mul_const, hmass, one_mul]
    have hbound (y : Euclidean d) :
        ‖k y * (f (x - ε • y) - f x)‖ ≤ ‖k y‖ * a := by
      by_cases hy : y ∈ support k
      · have hdist : dist x (x - ε • y) < r := by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hεpos.le]
          exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (hs hy)) hεpos).trans
            ((lt_div_iff₀ hR).mp hsmall)
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hfx : dist (f x) (f (x - ε • y)) < a := hmod hdist hx
        rw [dist_comm, dist_eq_norm] at hfx
        exact hfx.le
      · simp [notMem_support.mp hy]
    rw [dist_comm, dist_eq_norm, herror]
    calc
      _ ≤ ∫ y, ‖k y‖ * a ∂volume :=
        norm_integral_le_of_norm_le (hk.norm.mul_const a) (Eventually.of_forall hbound)
      _ = A * a := integral_mul_const a _
      _ < (A + 1) * a := mul_lt_mul_of_pos_right (lt_add_one A) ha
      _ = η := by
        dsimp [a]
        rw [mul_div_cancel₀ _ (show A + 1 ≠ 0 by positivity)]

/-- Translations are strongly continuous in finite `Lp`. Approximate identities
recover `Lp` inputs in norm and bounded uniformly continuous inputs uniformly.
Compactly supported mass-one dilates recover continuous inputs locally uniformly.
Bounded kernels also recover locally integrable inputs at each Lebesgue point. -/
theorem translationContinuityAndApproximateIdentities :
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜],
    (∀ {p : ℝ≥0∞}, 1 ≤ p → p < ∞ →
      ∀ f : Lp 𝕜 p (volume : Measure (Euclidean d)),
        Tendsto (fun y => ‖lpTranslate y f - f‖) (𝓝 0) (𝓝 0)) ∧
    (∀ {k : ℝ → Euclidean d → 𝕜}, IsApproximateIdentity k →
      (∀ {p : ℝ≥0∞}, 1 ≤ p → p < ∞ →
        ∀ {f : Euclidean d → 𝕜}, MemLp f p volume →
          (∀ ε > 0, (∀ᵐ x ∂volume, convolutionExistsAt (k ε) f x) ∧
            MemLp (convolution (k ε) f) p volume) ∧
          Tendsto (fun ε => lpNorm (fun x => convolution (k ε) f x - f x) p volume)
            (𝓝[>] 0) (𝓝 0)) ∧
      (∀ {f : Euclidean d → 𝕜}, UniformContinuous f →
        (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
          (∀ ε > 0, ∀ x, convolutionExistsAt (k ε) f x) ∧
          TendstoUniformly (fun ε => convolution (k ε) f) f (𝓝[>] 0))) ∧
    (∀ [MeasurableSpace 𝕜] [BorelSpace 𝕜] (k : Euclidean d → 𝕜),
      HasCompactSupport k → (∫ y, k y ∂volume) = 1 →
      (BddAbove (range fun y => ‖k y‖) →
        ∀ (f : Euclidean d → 𝕜) (hf : LocallyIntegrable f volume),
        (∀ ε > 0, ∀ x, convolutionExistsAt (scaledKernel k ε) f x) ∧
        ∀ x, Maximal.IsLebesguePoint f hf x →
          Tendsto (fun ε => convolution (scaledKernel k ε) f x) (𝓝[>] 0) (𝓝 (f x))) ∧
      (∀ f : Euclidean d → 𝕜, Continuous f →
        (∀ ε > 0, ∀ x, convolutionExistsAt (scaledKernel k ε) f x) ∧
        TendstoLocallyUniformly (fun ε => convolution (scaledKernel k ε) f) f (𝓝[>] 0))) := by
  intro d hd 𝕜 h𝕜
  have hdpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hfinite f
    let : Fact (1 ≤ p) := ⟨hp⟩
    exact lpTranslation_norm_tendsto_zero hdpos hfinite f
  · intro k hk
    constructor
    · intro p hp hfinite f hf
      obtain ⟨hexists, hlim⟩ := approximateRecoveryLp hdpos hk hp hfinite.ne hf
      refine ⟨hexists, ?_⟩
      simpa only [lpNorm, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    · intro f hf hb
      exact approximateRecoveryUniform hdpos hk hf hb
  · intro hmeas hborel k hcompact hmass
    have hk : Integrable k volume := by
      by_contra h
      exact zero_ne_one ((integral_undef h).symm.trans hmass)
    have hkm := hk.aestronglyMeasurable.aemeasurable
    refine ⟨?_, ?_⟩
    · intro hbound f hf
      exact ⟨scaledConvolutionExistsAt k f hkm hbound hcompact hf,
        scaledConvolutionTendsto k f hkm hbound hcompact hmass hf⟩
    · intro f hf
      exact scaledRecoveryContinuous hk hcompact hmass hf

end AN06.Convolution
