import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_01
import Mathlib.Analysis.CStarAlgebra.Spectrum

namespace FourVolumeAnalysis.AN09
open Polynomial

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma compressPolynomial (T : H →L[ℂ] H) (j : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K)
    (hU : UnitaryPowerDilationValue T j U) (p : Polynomial ℂ) (x : H) :
    j.toContinuousLinearMap.adjoint (aeval (U : K →L[ℂ] K) p (j x)) = aeval T p x := by
  refine p.induction_on' ?_ ?_
  · intro p q hp hq
    simp only [map_add, add_apply, hp, hq]
  · intro n a
    have e : ((U : K →L[ℂ] K) ^ n) (j x) = (U ^ n) (j x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ' U]
        exact congrArg U ih
    simp only [aeval_monomial, mul_apply_eq_comp,
      ContinuousLinearMap.algebraMap_apply, map_smul, e, hU n x]

theorem vonNeumannInequality : Specs.FourVolumeAnalysis.AN09.vonNeumannInequality := by
  intro H _ _ _ T hT p
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ p.continuous.norm.continuousOn
  have hmax : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ ‖p.eval z‖ :=
    fun w hw => hm (show w ∈ Metric.sphere (0 : ℂ) 1 by simpa using hw)
  refine ⟨z, by simpa using hz, hmax, ?_⟩
  cases subsingleton_or_nontrivial H with
  | inl h =>
    rw [Subsingleton.elim (aeval T p) 0, norm_zero]
    exact norm_nonneg _
  | inr h =>
    obtain ⟨K, _, _, _, j, U, hU⟩ := existsMinimalUnitaryDilation T hT
    have : Nontrivial K := j.injective.nontrivial
    have hu : (U : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K) :=
      (Unitary.linearIsometryEquiv.symm U).property
    have bound : ‖aeval (U : K →L[ℂ] K) p‖ ≤ ‖p.eval z‖ := by
      rw [← cfc_polynomial p _ (isStarNormal_of_mem_unitary hu)]
      exact norm_cfc_le (norm_nonneg _) fun w hw =>
        hmax w (spectrum.norm_eq_one_of_unitary hu hw)
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    rw [← compressPolynomial T j U hU.1 p x]
    have hj : ‖j.toContinuousLinearMap.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact j.norm_toContinuousLinearMap_le
    refine (j.toContinuousLinearMap.adjoint.le_of_opNorm_le hj _).trans ?_
    rw [one_mul, ← j.norm_map x]
    exact (aeval (U : K →L[ℂ] K) p).le_of_opNorm_le bound _

end FourVolumeAnalysis.AN09
