import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Canonical
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.RealAnalytic
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.SmoothNonanalyticExample
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open D13Unified D13Unified.Ch06.RealAnalytic Set
open Specs.D13Unified.Ch06.SmoothNonanalyticExample
open scoped ContDiff
namespace FourVolumes.EQ02

theorem analytic_dependence :
  ∀ (n m : ℕ) (F : ParameterODE (Fin n → ℝ) (Fin m → ℝ)),
    CoordinateRealAnalyticOn (fieldData ⁻¹' F.domain)
      (fun q => F.eval (fieldData q).1.1 (fieldData q).1.2 (fieldData q).2) →
    IsOpen (solutionDomain F) ∧
    CoordinateRealAnalyticOn
      {q : Fin (n + m + 2) → ℝ | (q 0, fieldData (Fin.tail q)) ∈ solutionDomain F}
      (fun q => solutionValue F (q 0) (fieldData (Fin.tail q)).1.1
        (fieldData (Fin.tail q)).1.2 (fieldData (Fin.tail q)).2) := by
  intro n m F hf
  exact ⟨D13Unified.Ch05.OpenDomain.open_domain F (analytic_field_locallyLipschitz F hf),
    (real_analytic_dependence n m F hf).2⟩

theorem smooth_constant_velocity :
  ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => gValue z.2) ∧
  (∀ p : ℝ,
    MaximalClassicalSolution univ (fun _ _ => gValue p) univ (fun t => t * gValue p) ∧
    BasedAt univ (fun t => t * gValue p) 0 0 ∧
    ∀ I y, ClassicalIVP univ (fun _ _ => gValue p) I y 0 0 →
      EqOn y (fun t => t * gValue p) I) ∧
  ∀ t : ℝ, t ≠ 0 →
    (∀ n : ℕ, iteratedDeriv n (fun p => t * gValue p) 0 = 0) ∧
    ¬ AnalyticAt ℝ (fun p => t * gValue p) 0 := by
  have hg : ContDiff ℝ ∞ gValue := SmoothNonanalytic.smooth
  refine ⟨hg.comp contDiff_snd, ?_, ?_⟩
  · intro p
    have hd : ∀ t : ℝ, HasDerivAt (fun r => r * gValue p) (gValue p) t := by
      intro t
      simpa using (hasDerivAt_id' t).mul_const (gValue p)
    refine ⟨⟨⟨⟨ordConnected_univ, nontrivial_univ⟩, fun _ _ => mem_univ _,
      (continuous_id.mul continuous_const).continuousOn, continuousOn_const,
      fun t _ => (hd t).hasDerivWithinAt⟩, fun _ _ _ _ => subset_univ _⟩,
      ⟨mem_univ _, zero_mul _⟩, ?_⟩
    intro I y hy t ht
    have h := (hy.1.rebase hy.2.1).2.2.2.2.2 t ht
    simpa [hy.2.2, intervalIntegral.integral_const] using h
  · intro t ht
    have flat : ∀ n : ℕ, iteratedDeriv n (fun p => t * gValue p) 0 = 0 := by
      intro n
      rw [iteratedDeriv_const_mul_field, SmoothNonanalytic.flat_forcing n, mul_zero]
    refine ⟨flat, fun ha => ?_⟩
    have hp := ha.hasFPowerSeriesAt
    have hz : FormalMultilinearSeries.ofScalars ℝ
        (fun n => iteratedDeriv n (fun p => t * gValue p) 0 / (n.factorial : ℝ)) = 0 := by
      ext n
      simp [flat]
    rw [hz] at hp
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hp.eventually_eq_zero
    have heq := he (show dist (ε / 2) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    change t * SmoothNonanalytic.g (ε / 2) = 0 at heq
    rw [SmoothNonanalytic.g_of_pos (half_pos hε)] at heq
    exact mul_ne_zero ht (Real.exp_pos _).ne' heq

end FourVolumes.EQ02
