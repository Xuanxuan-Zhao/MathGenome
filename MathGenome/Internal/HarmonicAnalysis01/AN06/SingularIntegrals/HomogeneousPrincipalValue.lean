import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousPrincipalValue
import MathGenome.Internal.FourierSobolev.P102.U2.MaximalTruncation

/-!
# Smooth homogeneous principal-value convolution

Homogeneity supplies the size and gradient estimates needed for the polar
cancellation, the test principal value, and the compact-L² representation.
-/

open MeasureTheory Set Metric Filter
open scoped NNReal Topology

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)
open P102.U2.CZLpData (gradientNorm)
open P102.U2.MaximalTruncationData (KernelRegularity Tests)

noncomputable section

/-- A (C^1), degree (-d) convolution kernel with zero spherical mean. -/
abbrev HomogeneousKernel {d : ℕ} (k : Euclidean d → ℂ) :=
  Specs.AN06.SingularIntegrals.HomogeneousKernel k

/-- The test principal value uses the shared radial truncation. -/
abbrev principalValue {d : ℕ} (k : Euclidean d → ℂ) (φ : Tests d) (x : Euclidean d) :=
  Specs.AN06.SingularIntegrals.principalValue k φ x

/-- Agreement of the bounded L² action with the test principal values. -/
abbrev SmoothL2Action {d : ℕ} (T : Operator d) (k : Euclidean d → ℂ) :=
  Specs.AN06.SingularIntegrals.SmoothL2Action T k

private lemma fderiv_homogeneous {d : ℕ} {k : Euclidean d → ℂ}
    (hk : HomogeneousKernel k) (r : ℝ) (hr : 0 < r) (z : Euclidean d) (hz : z ≠ 0) :
    fderiv ℝ k (r • z) = ((r ^ (d + 1))⁻¹ : ℝ) • fderiv ℝ k z := by
  have hne : ∀ᶠ w : Euclidean d in 𝓝 z, w ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hz
  have he : (fun w => k (r • w)) =ᶠ[𝓝 z] fun w => ((r ^ d)⁻¹ : ℝ) • k w :=
    hne.mono fun w hw => hk.homogeneous r hr w hw
  have hd : DifferentiableAt ℝ k z :=
    (hk.contDiff.differentiableOn (by norm_num) z hz).differentiableAt hne
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_fun_const_smul hd] at h
  calc
    fderiv ℝ k (r • z) = r⁻¹ • (r • fderiv ℝ k (r • z)) := by
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    _ = ((r ^ (d + 1))⁻¹ : ℝ) • fderiv ℝ k z := by
      rw [h, smul_smul, pow_succ, mul_inv_rev]

private lemma gradientNorm_homogeneous {d : ℕ} {k : Euclidean d → ℂ}
    (hk : HomogeneousKernel k) (r : ℝ) (hr : 0 < r) (z : Euclidean d) (hz : z ≠ 0) :
    gradientNorm k (r • z) = ((r ^ (d + 1))⁻¹ : ℝ) • gradientNorm k z := by
  let c : ℝ := (r ^ (d + 1))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  unfold gradientNorm ExpandedFA.SingularIntegrals.StandardConvolution.kernelGradientNorm
  rw [fderiv_homogeneous hk r hr z hz]
  change Real.sqrt (∑ i : Fin d,
    ‖(c • fderiv ℝ k z) (ExpandedFA.Fourier.basisVector i)‖ ^ 2) = c * _
  simp only [smul_apply, norm_smul, Real.norm_of_nonneg hc, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma gradientNorm_continuousOn {d : ℕ} {k : Euclidean d → ℂ}
    (hk : HomogeneousKernel k) :
    ContinuousOn (gradientNorm k) ({0}ᶜ : Set (Euclidean d)) := by
  have hd := hk.contDiff.continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl
  unfold gradientNorm ExpandedFA.SingularIntegrals.StandardConvolution.kernelGradientNorm
  exact (continuousOn_finsetSum _ fun _ _ => (hd.clm_apply continuousOn_const).norm.pow 2).sqrt

/-- A bound on the sphere scales to a pointwise bound off the origin. -/
private lemma bound_of_homogeneous {d n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Euclidean d → F}
    (hg : ContinuousOn g ({0}ᶜ : Set (Euclidean d)))
    (hscale : ∀ (r : ℝ), 0 < r → ∀ z : Euclidean d, z ≠ 0 →
      g (r • z) = ((r ^ n)⁻¹ : ℝ) • g z) :
    ∃ B : ℝ≥0, ∀ z : Euclidean d, z ≠ 0 → ‖g z‖ ≤ (B : ℝ) / ‖z‖ ^ n := by
  have hs : sphere (0 : Euclidean d) 1 ⊆ ({0}ᶜ : Set (Euclidean d)) := by
    intro z hz
    change z ≠ 0
    rintro rfl
    simp at hz
  obtain ⟨C, hC⟩ :=
    (isCompact_sphere (0 : Euclidean d) 1).exists_bound_of_continuousOn (hg.mono hs)
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun z hz => ?_⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let u : Euclidean d := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hz]
  have hus : u ∈ sphere (0 : Euclidean d) 1 := mem_sphere_zero_iff_norm.mpr hu
  have hzu : ‖z‖ • u = z := by simp [u, smul_smul, hz]
  have he := hscale ‖z‖ hzpos u (hs hus)
  rw [hzu] at he
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hC u hus).trans (le_max_left _ _)) (by positivity)

/-- Both scale-invariant estimates follow from continuity on the sphere. -/
theorem homogeneous_kernel_bounds {d : ℕ} (k : Euclidean d → ℂ) (hk : HomogeneousKernel k) :
    ∃ B : ℝ≥0, KernelRegularity k B ∧ KernelSize (convolutionKernel k) B := by
  obtain ⟨M, hM⟩ := bound_of_homogeneous hk.contDiff.continuousOn hk.homogeneous
  obtain ⟨N, hN⟩ := bound_of_homogeneous (gradientNorm_continuousOn hk)
    (gradientNorm_homogeneous hk)
  let B := max M N
  refine ⟨B, ⟨hk.contDiff, hk.homogeneous, hk.sphereMeanZero, ?_⟩, ?_⟩
  · intro z hz
    have hNB : (N : ℝ) ≤ (B : ℝ) := NNReal.coe_mono (le_max_right _ _)
    exact (Real.le_norm_self _).trans
      ((hN z hz).trans (div_le_div_of_nonneg_right hNB (by positivity)))
  · intro x y hxy
    have hMB : (M : ℝ) ≤ (B : ℝ) := NNReal.coe_mono (le_max_left _ _)
    exact (hM (x - y) (sub_ne_zero.mpr hxy)).trans
      (div_le_div_of_nonneg_right hMB (by positivity))

theorem homogeneous_annular_cancellation {d : ℕ} (hd : 0 < d) (k : Euclidean d → ℂ)
    (hk : HomogeneousKernel k) (ε R : ℝ) (_hε : 0 < ε) :
    (∫ z in {z : Euclidean d | ε < ‖z‖ ∧ ‖z‖ < R}, k z ∂volume) = 0 := by
  obtain ⟨B, hB, _⟩ := homogeneous_kernel_bounds k hk
  exact P102.U2.MaximalTruncation.annular_cancellation hd hB ε R

/-- All positive-radius cutoffs exist absolutely, and converge at every point
for every smooth compactly supported input. -/
theorem homogeneous_smooth_principal_value {d : ℕ} (hd : 0 < d) (k : Euclidean d → ℂ)
    (hk : HomogeneousKernel k) (φ : Tests d) (x : Euclidean d) :
    (∀ ε : ℝ, 0 < ε →
      IntegrableOn (fun y => k (x - y) * φ y) {y | ε < ‖x - y‖} volume) ∧
    Tendsto (fun ε => radialTruncation (convolutionKernel k) φ ε x)
      (𝓝[>] 0) (𝓝 (principalValue k φ x)) := by
  obtain ⟨B, hB, _⟩ := homogeneous_kernel_bounds k hk
  exact P102.U2.MaximalTruncation.smooth_principal_value d hd k B hB φ x

private lemma standardKernel_of_homogeneous {d : ℕ} (k : Euclidean d → ℂ) (T : Operator d)
    (hs : OffSupport T (convolutionKernel k)) (B : ℝ≥0) (hB : KernelRegularity k B)
    (hsize : KernelSize (convolutionKernel k) B) :
    ∃ A : ℝ≥0, StandardKernel T (convolutionKernel k) 1 A := by
  let D : ℝ≥0 := (d : ℝ≥0) * B * 2 ^ (d + 1)
  let A := max B D
  have hBA : (B : ℝ) ≤ (A : ℝ) := NNReal.coe_mono (le_max_left _ _)
  have hDA : (D : ℝ) ≤ (A : ℝ) := NNReal.coe_mono (le_max_right _ _)
  have hk : Measurable k :=
    measurable_of_continuousOn_compl_singleton 0 hB.contDiff.continuousOn
  have hp (r : ℝ) : r ^ ((d : ℝ) + 1) = r ^ (d + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hdif (a h : Euclidean d) (ha : a ≠ 0) (hh : 2 * ‖h‖ ≤ ‖a‖) :
      ‖k a - k (a - h)‖ ≤ (A : ℝ) * ‖h‖ / ‖a‖ ^ (d + 1) := by
    rw [norm_sub_rev]
    calc
      ‖k (a - h) - k a‖ ≤ (D : ℝ) * ‖h‖ / ‖a‖ ^ (d + 1) := by
        simpa [D] using P102.U2.CZLp.kernel_difference_of_gradient k B hB.contDiff hB.gradient
          a h ha (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDA (norm_nonneg _))
        (by positivity)
  refine ⟨A, ⟨?_, hs, zero_lt_one, le_rfl, ?_, ?_, ?_⟩⟩
  · exact (hk.comp (continuous_fst.sub continuous_snd).measurable).comp measurable_subtype_coe
  · intro x y hxy
    exact (hsize x y hxy).trans (div_le_div_of_nonneg_right hBA (by positivity))
  · intro x y x' hxy hh
    have h := hdif (x - y) (x - x') (sub_ne_zero.mpr hxy) hh
    have he : x - y - (x - x') = x' - y := by abel
    simpa [he, hp, Real.rpow_one, convolutionKernel, Specs.AN06.SingularIntegrals.convolutionKernel]
      using h
  · intro x y y' hxy hh
    have h := hdif (x - y) (y' - y) (sub_ne_zero.mpr hxy) (by rwa [norm_sub_rev])
    have he : x - y - (y' - y) = x - y' := by abel
    simpa [he, hp, Real.rpow_one, convolutionKernel, Specs.AN06.SingularIntegrals.convolutionKernel,
      norm_sub_rev y' y] using h

/-- The L² agreement on smooth tests gives the off-support formula on every
compactly supported L² input, and both Calderón–Zygmund kernel formulations. -/
theorem homogeneous_kernel_representation {d : ℕ} (hd : 0 < d) (k : Euclidean d → ℂ)
    (T : Operator d) (hk : HomogeneousKernel k) (hT : SmoothL2Action T k) :
    (∃ A : ℝ≥0, KernelHypotheses T k A) ∧
    (∃ A : ℝ≥0, StandardKernel T (convolutionKernel k) 1 A) ∧
    (∀ (f : Euclidean d → ℂ), MemLp f 2 volume → ∀ S : Set (Euclidean d),
      IsCompact S → (∀ᵐ y ∂volume, y ∉ S → f y = 0) →
      ∀ x ∉ S, Integrable (fun y => k (x - y) * f y) volume) := by
  obtain ⟨B, hB, hsize⟩ := homogeneous_kernel_bounds k hk
  obtain ⟨C, hC⟩ := P102.U2.MaximalTruncation.kernel_representation
  obtain ⟨hkernel, hintegrable⟩ := hC d hd k B T hB hT
  exact ⟨⟨C d * B, hkernel⟩, standardKernel_of_homogeneous k T hkernel.offSupport B hB hsize,
    hintegrable⟩

end

end AN06.SingularIntegrals
