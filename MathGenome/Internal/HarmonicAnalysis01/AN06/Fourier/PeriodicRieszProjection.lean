import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.DirichletSums
import MathGenome.Internal.FourierSobolev.P102.U3.PeriodicPartialSums
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.PeriodicRieszProjection

/-! The Riesz projection theorem on the probability circle. -/

noncomputable section

open MeasureTheory
open P102.Periodic.PartialSums
  (coefficientFunctional coefficientFunctional_eq coefficient_toSpace coefficient_mode
    modes_dense shiftedProjection shiftedProjection_mode shiftedProjection_bound
    positiveProjection finiteSum finiteSum_apply)

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

namespace PeriodicRieszProjection

open PeriodicRieszProjectionSpec
variable (p : Exponent)

private theorem shiftedProjection_on_polynomials (H : Operator p)
    (hH : P102.Periodic.Conjugation.AgreesOnPolynomials 1 p H) (m : ℤ) :
    ProjectionOnPolynomials p m (shiftedProjection 1 p H m) := by
  intro c
  change shiftedProjection 1 p H m
      (toSpace p (Finsupp.linearCombination ℂ (fun k : ℤ => fourier k) c)) =
    toSpace p (Finsupp.linearCombination ℂ (fun k : ℤ =>
      if m ≤ k then fourier k else 0) c)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg (c k • ·)
  by_cases hk : m ≤ k <;> simpa only [hk, ite_true, ite_false, map_zero] using
    shiftedProjection_mode 1 p H hH m k

private theorem shiftedProjection_coefficient (H : Operator p)
    (hH : P102.Periodic.Conjugation.AgreesOnPolynomials 1 p H)
    (m : ℤ) (f : Space p) (k : ℤ) :
    P102.Periodic.coefficient 1 (shiftedProjection 1 p H m f) k =
      if m ≤ k then P102.Periodic.coefficient 1 f k else 0 := by
  have heq :
      (coefficientFunctional 1 p k).comp (shiftedProjection 1 p H m) =
        if m ≤ k then coefficientFunctional 1 p k else 0 := by
    apply ContinuousLinearMap.ext_on (modes_dense 1 p)
    rintro _ ⟨n, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, shiftedProjection_mode 1 p H hH]
    by_cases hkn : k = n
    · subst n
      by_cases hk : m ≤ k <;> simp [hk]
    · have hzero : coefficientFunctional 1 p k
          (toSpace p (P102.Periodic.mode 1 n)) = 0 := by
        rw [coefficientFunctional_eq, coefficient_toSpace, coefficient_mode, ite_eq_right hkn]
      by_cases hn : m ≤ n <;> by_cases hk : m ≤ k <;>
        simp only [hn, hk, ite_true, ite_false, map_zero, zero_apply, hzero]
  have h := congrArg (fun U : Space p →L[ℂ] ℂ => U f) heq
  by_cases hk : m ≤ k <;>
    simpa only [hk, ite_true, ite_false, ContinuousLinearMap.comp_apply,
      zero_apply, coefficientFunctional_eq] using h

private theorem projection_unique (m : ℤ) (P U : Operator p)
    (hP : ProjectionOnPolynomials p m P) (hU : ProjectionOnPolynomials p m U) :
    U = P := by
  apply ContinuousLinearMap.ext
  intro f
  refine (P102.Periodic.Conjugation.polynomialEmbedding_dense 1 p).induction_on f
    (isClosed_eq U.continuous P.continuous) (fun c => ?_)
  exact (hU c).trans (hP c).symm

private theorem shiftedProjection_idempotent (H : Operator p)
    (hH : P102.Periodic.Conjugation.AgreesOnPolynomials 1 p H) (m : ℤ) :
    let P := shiftedProjection 1 p H m
    P.comp P = P := by
  dsimp only
  apply ContinuousLinearMap.ext_on (modes_dense 1 p)
  rintro _ ⟨n, rfl⟩
  by_cases hn : m ≤ n <;>
    simp [ContinuousLinearMap.comp_apply, shiftedProjection_mode 1 p H hH, hn]

end PeriodicRieszProjection

open PeriodicRieszProjectionSpec PeriodicRieszProjection in
/-- The conjugate multiplier and all threshold projections on the circle, together
with norm convergence of the ordinary symmetric Fourier partial sums. -/
theorem periodic_riesz_projection : PeriodicRieszProjectionSpec.RieszProjection := by
  intro p
  obtain ⟨⟨H, _, _, hH, hsymbol, _, hunique⟩, S, C, hS, hC, htendsto⟩ :=
    P102.Periodic.PartialSums.full_theorem 1 p
  refine ⟨⟨H, hH, hsymbol, hunique⟩, ?_, ⟨S, C, hC, ?_, htendsto⟩⟩
  · refine ⟨shiftedProjection 1 p H, ‖positiveProjection 1 p H‖₊, ?_,
      shiftedProjection_on_polynomials p H hH,
      shiftedProjection_coefficient p H hH,
      shiftedProjection_idempotent p H hH, fun m U hU => ?_⟩
    · intro m
      exact (shiftedProjection 1 p H m).opNorm_le_bound (norm_nonneg _)
        (shiftedProjection_bound 1 p H m)
    · exact projection_unique p m _ U (shiftedProjection_on_polynomials p H hH m) hU
  · intro N f
    rw [hS]
    filter_upwards [ContinuousMap.coeFn_toLp (p := p.val) (𝕜 := ℂ)
      PeriodicRieszProjectionSpec.haar (finiteSum 1 N f)] with x hx
    change _ = partialSum N f x
    exact hx.trans (finiteSum_apply 1 N f x)

end AN06.Fourier
