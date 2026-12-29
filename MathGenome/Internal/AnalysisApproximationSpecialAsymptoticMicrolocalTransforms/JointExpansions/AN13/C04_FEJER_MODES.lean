import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_PROJECTION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FejerLp
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C04_FEJER_MODES
import Mathlib.Order.Filter.AtTopBot.Interval

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace JointExpansions.AN13
open Periodic
local notation "τ" => (2 * Real.pi)
theorem symmetricFourierProjection :
  ∀ F : Lp ℂ 2 haar,
    let e : ℤ → Lp ℂ 2 haar := fourierLp 2
    let S := fun n => ∑ k ∈ frequencies n, coefficient F k • e k
    (∀ (f : Periodic.Circle → ℂ), f =ᵐ[haar] F → ∀ n, ⇑(S n) =ᵐ[haar] partialSum n f) ∧
    (∀ n,
      let V := Submodule.span ℂ (e '' (frequencies n : Set ℤ))
      letI : FiniteDimensional ℂ V :=
        Module.Finite.span_of_finite ℂ ((frequencies n).finite_toSet.image e)
      S n = V.starProjection F) ∧
    Tendsto S atTop (𝓝 F) := by
  intro F e S
  have hc (k : ℤ) : coefficient F k = fourierCoeff F k :=
    P102.Periodic.coefficient_eq_fourierCoeff τ F k
  refine ⟨?_, ?_, ?_⟩
  · intro f hf n
    refine (Lp.coeFn_finsetSum (frequencies n) (fun k => coefficient F k • e k)).trans ?_
    have h : (∑ k ∈ frequencies n, ⇑(coefficient F k • e k)) =ᵐ[haar]
        ∑ k ∈ frequencies n, coefficient f k • ⇑(mode k) := by
      refine eventuallyEq_sum fun k _ => (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [coeFn_fourierLp (T := τ) 2 k] with x hx
      change coefficient F k * fourierLp (T := τ) 2 k x = coefficient f k * mode k x
      rw [hx, show coefficient f k = coefficient F k from
        P102.Periodic.coefficient_congr τ f F hf k]
    refine h.trans (Eventually.of_forall fun x => ?_)
    rw [Finset.sum_apply]
    rfl
  · intro n V
    letI : FiniteDimensional ℂ V := Module.Finite.span_of_finite ℂ ((frequencies n).finite_toSet.image e)
    have hi (k : ℤ) : coefficient F k = ⟪e k, F⟫_ℂ := by
      rw [hc, ← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]
    have hu := (finiteProjection ℂ _ e orthonormal_fourier (frequencies n) F).2.1
    unfold S
    simp_rw [hi]
    symm
    apply hu
    refine ⟨V.starProjection_apply_mem F, ?_⟩
    rw [← dist_eq_norm]
    exact V.dist_starProjection_eq_infDist F
  · unfold S
    simp_rw [hc]
    exact (hasSum_fourier_series_L2 F).comp (Finset.tendsto_Icc_neg (R := ℤ))

theorem fejerConvergence : Specs.JointExpansions.AN13.fejerConvergence :=
  ⟨FejerLp.uniformComplex, FejerLp.uniformReal, FejerLp.realValued,
    FejerLp.lpComplex, FejerLp.lpReal, FejerLp.classesComplex, FejerLp.classesReal,
    FejerKernel.pointwise⟩

end JointExpansions.AN13
