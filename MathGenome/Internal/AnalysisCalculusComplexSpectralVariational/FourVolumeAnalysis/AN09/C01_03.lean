import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ShiftSpectrum

noncomputable section
namespace FourVolumeAnalysis.AN09

private theorem coordinates (M : ℝ) (x : ComplexPlane2) :
    nilpotentMatrix M x 0 = (M : ℂ) * x 1 ∧ nilpotentMatrix M x 1 = 0 := by
  simp [nilpotentMatrix, EuclideanSpace.single, mul_comm]

private theorem inverse_formula {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (N : A) (hN : N * N = 0) (z : ℂ) (hz : z ≠ 0) :
    z ∈ resolventSet ℂ N ∧ resolvent N z = z⁻¹ • (1 : A) + (z⁻¹)^2 • N := by
  let B := z⁻¹ • (1 : A) + (z⁻¹)^2 • N
  have h : z * (z⁻¹)^2 = z⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  have hr : (algebraMap ℂ A z - N) * B = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul]
    simp only [B, smul_add, mul_add, mul_smul_comm, mul_one, hN, smul_zero, add_zero,
      smul_smul, mul_inv_cancel₀ hz, one_smul, h, add_sub_cancel_right]
  have hl : B * (algebraMap ℂ A z - N) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one]
    simp only [B, smul_add, add_mul, smul_mul_assoc, one_mul, hN, smul_zero, add_zero,
      smul_smul, mul_inv_cancel₀ hz, one_smul, h, add_sub_cancel_right]
  have hm := spectrum.mem_resolventSet_of_left_right_inverse hr hl
  exact ⟨hm, left_inv_eq_right_inv (resolventLaws N z hm).2 hr⟩

theorem shiftAndNilpotent : ShiftSpec.shiftAndNilpotent := by
  refine ⟨shiftInterior, shiftCircle, shiftExterior, ?_⟩
  intro M hM
  let N := nilpotentMatrix M
  have hN : N * N = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change (N x 1) • (EuclideanSpace.single 0 (M : ℂ) : ComplexPlane2) = 0
    rw [show N x 1 = 0 from (coordinates M x).2, zero_smul]
  refine ⟨coordinates M, (sq N).trans hN, ?_, ?_⟩
  · have hz : ∀ z ∈ spectrum ℂ N, z = 0 := by
      intro z h
      by_contra hn
      exact h (inverse_formula N hN z hn).1
    obtain ⟨w, hw⟩ := spectrum.nonempty N
    rw [hz w hw] at hw
    exact Set.Subset.antisymm (fun z h => hz z h) (Set.singleton_subset_iff.mpr hw)
  · intro z hz
    have hf := (inverse_formula N hN z hz).2
    refine ⟨hf, ?_⟩
    let e : ComplexPlane2 := EuclideanSpace.single 1 1
    have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
    have hc : resolvent N z e 0 = (z⁻¹)^2 * (M : ℂ) := by
      rw [hf]
      change z⁻¹ * e 0 + (z⁻¹)^2 * (N e 0) = _
      rw [show N e 0 = (M : ℂ) * e 1 from (coordinates M e).1]
      simp [e, EuclideanSpace.single]
    calc
      M / ‖z‖^2 = ‖resolvent N z e 0‖ := by
        rw [hc, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hM, inv_pow, div_eq_mul_inv, mul_comm]
      _ ≤ ‖resolvent N z e‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖resolvent N z‖ * ‖e‖ := (resolvent N z).le_opNorm e
      _ = ‖resolvent N z‖ := by rw [he, mul_one]

end FourVolumeAnalysis.AN09
