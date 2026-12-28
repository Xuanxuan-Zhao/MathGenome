import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.IntegratedEstimates
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.QuadraticRemainder
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D02_07

open MeasureTheory Metric

namespace FourVolumeAnalysis.AN02

theorem integratedEstimates
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (c : P) (R : ℝ) (f : P → S → Y) (D : P → S → P →L[ℝ] Y) (k : S → ℝ) :
    0 < R →
    (∀ p ∈ ball c R, AEStronglyMeasurable (f p) μ) →
    (∀ p ∈ ball c R, AEStronglyMeasurable (D p) μ) →
    Integrable (f c) μ → Integrable (D c) μ → Integrable k μ →
    (∀ᵐ s ∂μ, 0 ≤ k s ∧
      (∀ p ∈ ball c R, HasFDerivAt (fun x => f x s) (D p s) p) ∧
      ∀ p ∈ ball c R, ∀ q ∈ ball c R, ‖D p s - D q s‖ ≤ k s * ‖p - q‖) →
    let M₀ := fun s => ‖f c s‖ + R * ‖D c s‖ + R ^ 2 / 2 * k s
    let M₁ := fun s => ‖D c s‖ + R * k s
    let Φ := fun p => ∫ s, f p s ∂μ
    let L := fun p => ∫ s, D p s ∂μ
    let K := ∫ s, k s ∂μ
    Integrable M₀ μ ∧ Integrable M₁ μ ∧
    (∀ᵐ s ∂μ, ∀ p ∈ ball c R, ‖f p s‖ ≤ M₀ s ∧ ‖D p s‖ ≤ M₁ s) ∧
    (∀ p ∈ ball c R, Integrable (f p) μ ∧ Integrable (D p) μ) ∧
    ContDiffOn ℝ 1 Φ (ball c R) ∧
    (∀ p ∈ ball c R, HasFDerivAt Φ (L p) p) ∧
    (∀ p ∈ ball c R, ∀ q ∈ ball c R, ‖L p - L q‖ ≤ K * ‖p - q‖) ∧
    (∀ p ∈ ball c R, ∀ q ∈ ball c R,
      ‖Φ q - Φ p - L p (q - p)‖ ≤ K / 2 * ‖q - p‖ ^ 2) := by
  intro hR mf mD ifc iDc ik h M₀ M₁ Φ L K
  have hc : c ∈ ball c R := mem_ball_self hR
  have i₀ : Integrable M₀ μ :=
    (ifc.norm.add (iDc.norm.const_mul R)).add (ik.const_mul (R ^ 2 / 2))
  have i₁ : Integrable M₁ μ := iDc.norm.add (ik.const_mul R)
  have bounds : ∀ᵐ s ∂μ, ∀ p ∈ ball c R, ‖f p s‖ ≤ M₀ s ∧ ‖D p s‖ ≤ M₁ s := by
    filter_upwards [h] with s hs
    obtain ⟨hk, hd, hl⟩ := hs
    intro p hp
    have hr : ‖p - c‖ ≤ R := (show ‖p - c‖ < R by
      rwa [mem_ball, dist_eq_norm] at hp).le
    constructor
    · have rem := quadraticRemainder (D := fun x => D x s) hd hk hl hc hp
      rw [norm_sub_rev c p] at rem
      have lin := (D c s).le_opNorm (p - c)
      have e := norm_le_norm_sub_add (f p s - f c s) (D c s (p - c))
      have a := mul_le_mul_of_nonneg_left hr (norm_nonneg (D c s))
      have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) hk
      dsimp [M₀]
      linarith only [norm_le_norm_sub_add (f p s) (f c s), e, lin, rem, a, b]
    · dsimp [M₁]
      linarith only [norm_le_norm_sub_add (D p s) (D c s), hl p hp c hc,
        mul_le_mul_of_nonneg_left hr hk]
  have slices (p) (hp : p ∈ ball c R) : Integrable (f p) μ ∧ Integrable (D p) μ :=
    ⟨i₀.mono' (mf p hp) (bounds.mono fun _ hs => (hs p hp).1),
     i₁.mono' (mD p hp) (bounds.mono fun _ hs => (hs p hp).2)⟩
  have deriv (p) (hp : p ∈ ball c R) : HasFDerivAt Φ (L p) p := by
    refine (dominatedFDerivAt_integral μ (ball c R) p f (D p) M₁ isOpen_ball hp
      (mD p hp) mf (slices p hp).1 i₁ ?_).2.2
    filter_upwards [h, bounds] with s hs hb
    refine ⟨(norm_nonneg _).trans (hb p hp).2, hs.2.1 p hp, fun q hq => ?_⟩
    rw [norm_sub_rev q p]
    exact ballIncrementBound (D := fun x => D x s) hs.2.1 (fun x hx => (hb x hx).2) hp hq
  have lip (p) (hp : p ∈ ball c R) (q) (hq : q ∈ ball c R) :
      ‖L p - L q‖ ≤ K * ‖p - q‖ := by
    dsimp [L, K]
    rw [← integral_sub (slices p hp).2 (slices q hq).2, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (ik.mul_const _) (h.mono fun _ hs => hs.2.2 p hp q hq)
  have hK : 0 ≤ K := integral_nonneg_of_ae (h.mono fun _ hs => hs.1)
  refine ⟨i₀, i₁, bounds, slices, ?_, deriv, lip, ?_⟩
  · have hl : LipschitzOnWith ⟨K, hK⟩ L (ball c R) :=
      lipschitzOnWith_iff_norm_sub_le.mpr lip
    exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
      isOpen_ball.uniqueDiffOn).mpr ⟨by simp, L, contDiffOn_zero.mpr hl.continuousOn,
        fun p hp => (deriv p hp).hasFDerivWithinAt⟩
  · intro p hp q hq
    rw [norm_sub_rev q p]
    exact quadraticRemainder deriv hK lip hp hq

end FourVolumeAnalysis.AN02
