import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FrequencyScale
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SupportData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactTransform
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionConvolution

noncomputable section
open JointExpansions.AN19 MeasureTheory TopologicalSpace
open scoped FourierTransform Distributions
namespace JointExpansions.AN16.FrequencyScale
variable {n : ℕ}
local notation "aπ" => (2 * Real.pi)

private lemma big : 1 ≤ aπ := by linarith [Real.pi_gt_three]
private lemma pos : 0 < aπ := by positivity

private lemma support_scale {K : Set (E n)} (h : IsSupportSet K) (z : ComplexEuclidean n) :
    supportFunction K (imaginaryPart (aπ • z)) = aπ * supportFunction K (imaginaryPart z) := by
  have hi : imaginaryPart (aπ • z) = aπ • imaginaryPart z := by
    ext i
    change (aπ • z i).im = aπ * (z i).im
    simp [Complex.real_smul]
  rw [hi]
  let y := imaginaryPart z
  obtain ⟨x, hx, hm⟩ := h.2.1.exists_isMaxOn h.1
    (show ContinuousOn (fun t => inner ℝ t y) K from
      (continuous_id.inner continuous_const).continuousOn)
  have he : supportFunction K y = inner ℝ x y :=
    IsGreatest.csSup_eq ⟨⟨x, hx, rfl⟩, by rintro _ ⟨t, ht, rfl⟩; exact hm ht⟩
  rw [he, ← real_inner_smul_right]
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  simp only [real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hm ht) pos.le

private lemma weights (z : ComplexEuclidean n) :
    1 + ‖z‖ ≤ 1 + ‖aπ • z‖ ∧ 1 + ‖aπ • z‖ ≤ aπ * (1 + ‖z‖) := by
  rw [norm_smul, Real.norm_of_nonneg pos.le, mul_add, mul_one]
  exact ⟨add_le_add_right (le_mul_of_one_le_left (norm_nonneg _) big) _, add_le_add_left big _⟩

theorem polynomial : Expected.polynomial := by
  intro n K h F
  constructor
  · rintro ⟨N, C, hc, hb⟩
    refine ⟨N, C * aπ ^ N, by positivity, fun z => ?_⟩
    have e := hb (aπ • z)
    rw [support_scale h z] at e
    rw [mul_assoc C, ← mul_pow]
    exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (weights z).2 N) hc) (Real.exp_pos _).le)
  · rintro ⟨N, C, hc, hb⟩
    refine ⟨N, C, hc, fun w => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z, aπ • z = w := ⟨aπ⁻¹ • w, smul_inv_smul₀ pos.ne' _⟩
    rw [support_scale h z]
    exact (hb z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (weights z).1 N) hc) (Real.exp_pos _).le)

theorem rapid : Expected.rapid := by
  intro n K h F
  constructor
  · intro H N
    obtain ⟨C, hc, hb⟩ := H N (by positivity)
    refine ⟨C, hc, fun z => ?_⟩
    have e := hb (aπ • z)
    rw [support_scale h z] at e
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (weights z).1 (by simp)) hc)
      (Real.exp_pos _).le)
  · intro H M hM
    obtain ⟨C, hc, hb⟩ := H ⌈M⌉₊
    refine ⟨C * (aπ⁻¹) ^ (-M), by positivity, fun w => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z, aπ • z = w := ⟨aπ⁻¹ • w, smul_inv_smul₀ pos.ne' _⟩
    have e := hb z
    rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast] at e
    rw [support_scale h z, mul_assoc C, ← Real.mul_rpow (by positivity) (by positivity)]
    apply e.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ hc
    exact (Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg (Nat.le_ceil M))).trans
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        ((inv_mul_le_iff₀ pos).mpr (weights z).2) (neg_nonpos.mpr hM))

theorem integral : Expected.integral := by
  intro n f z
  apply integral_congr_ae
  filter_upwards with x
  have he : complexPairing x (aπ • z) = (aπ : ℂ) * complexPairing x z := by
    unfold complexPairing ExpandedFA.Fourier.PaleyWiener.complexPairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (x i : ℂ) * (aπ • z i) = _
    rw [Complex.real_smul, mul_left_comm]
    push_cast
    rfl
  rw [he]
  unfold complexPairing
  push_cast
  ring_nf

theorem restriction : Expected.restriction := by
  intro n f ξ
  have he (x : E n) : complexPairing x (ExpandedFA.Fourier.PaleyWiener.realFrequency ξ) =
      (dot x ξ : ℂ) := by
    unfold dot
    rw [real_inner_comm]
    simp [complexPairing, ExpandedFA.Fourier.PaleyWiener.complexPairing,
      ExpandedFA.Fourier.PaleyWiener.realFrequency, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
  simp only [fourierLaplaceIntegral, he, AN19.fourier]

theorem schwartz : Expected.schwartz := by
  intro n f ξ
  rw [← TemperedTransform.forward_apply]
  change (𝓕 f) (aπ⁻¹ • aπ • ξ) = _
  rw [inv_smul_smul₀ pos.ne']

theorem distribution : Expected.distribution := by
  intro n u h z
  unfold fourierLaplace
  rw [inv_smul_smul₀ pos.ne']

open P102.U4 in
theorem regular : Expected.regular := by
  intro n f hf hk
  have hs : P102.U4.relativeSupport (regularDistribution ⊤ f) ⊆ tsupport f :=
    regularDistribution_support_of_ae_zero f hf ⟨tsupport f, hk⟩
      (Filter.Eventually.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  have hc := regularDistribution_compactSupport_of_essential f hf
    ⟨⟨tsupport f, hk⟩, Filter.Eventually.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  obtain ⟨χ, _, U, hu, _, he⟩ := cutoff n ⊤ ⟨tsupport f, hk⟩ (Set.subset_univ _)
  let ψ : WholeTests n ℂ := TestFunction.postcompCLM Complex.ofRealCLM χ
  have hp (x) (hx : x ∈ U) : ψ x = 1 := by
    change (χ x : ℂ) = 1
    rw [he x hx, Complex.ofReal_one]
  have cut : IsSupportCutoff (regularDistribution ⊤ f) ψ := ⟨U, hs.trans hu, hp⟩
  refine ⟨hc, ?_⟩
  funext w
  obtain ⟨z, rfl⟩ : ∃ z, aπ • z = w := ⟨aπ⁻¹ • w, smul_inv_smul₀ pos.ne' _⟩
  refine (distribution _ hc z).trans (Eq.trans ?_ (integral f z).symm)
  refine ((JointAnalysis.AN11.compactExtension_spec _ hc).2.2 ψ cut
    (JointAnalysis.AN11.planeWave z)).trans ?_
  rw [regular_pairing n ℂ ⊤ f (hf.locallyIntegrableOn _)]
  simp only [Opens.coe_top, Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards with x
  change f x * ((JointAnalysis.AN11.planeWave z).val x * ψ x) =
    (JointAnalysis.AN11.planeWave z).val x * f x
  by_cases hx : x ∈ tsupport f
  · rw [hp x (hu hx), mul_one, mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, mul_zero]

end JointExpansions.AN16.FrequencyScale
