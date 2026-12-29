import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PositiveSpectrum
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.PositiveOperators
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.RealNonnegativeSpectralCalculus

noncomputable section
open ExpandedFA ExpandedFA.Unbounded MeasurableSpectralCalculus
open scoped NNReal Topology
namespace FourVolumes.EQ01.PositiveSpectrum
universe u

theorem realSpectrum : Expected.realSpectrum.{u} := by
  intro H _ _ _ A hA
  exact RealNonnegativeSpectralCalculus.real_nonnegative_spectral_calculus H A hA

theorem complexSpectrum : Expected.complexSpectrum.{u} := by
  intro H _ _ _ A hA
  have hs : A.adjoint = A := hA.2.1
  have hc : A.IsClosed := by
    rw [← hs]
    exact LinearPMap.adjoint_isClosed hA.1
  obtain ⟨E, hE⟩ :=
    (UnboundedNormalSpectralTheorem.selfadjoint_spectral H A hA.1 hc hs).1
  -- Positivity kills every negative band before the change of base.
  obtain ⟨C, hC, _⟩ :=
    RealNonnegativeSpectralCalculus.SupportWork.realResolves_nonnegative_rebase A E hE hA.2.2
  exact ⟨_, C, hC, measurable_spectral_calculus C, fun _ hf => unbounded_norm_sq C hf,
    SpectralProductAndSumDomains.product_rule C,
    RealNonnegativeSpectralCalculus.measurableIntegral_bounded_eq C,
    RealNonnegativeSpectralCalculus.StrongConvergenceWork.bounded_strong_convergence C⟩

open Filter MeasureTheory

section Pointwise
variable {a : ℕ → ℝ≥0 → ℝ} {f : ℝ≥0 → ℝ} {M : ℝ}

private theorem limitBound (ha : ∀ n, Measurable (a n)) (hb : ∀ n s, |a n s| ≤ M)
    (hl : ∀ s, Tendsto (fun n => a n s) atTop (𝓝 (f s))) :
    RealNonnegativeSpectralCalculus.IsBoundedMeasurable f :=
  ⟨measurable_of_tendsto_metrizable ha (tendsto_pi_nhds.mpr hl), M,
    fun s => le_of_tendsto (hl s).abs (Eventually.of_forall fun n => hb n s)⟩

theorem realPointwise {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (C : RealNonnegativeSpectralCalculus.Calculus (H := H))
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n s, |a n s| ≤ M)
    (hl : ∀ s, Tendsto (fun n => a n s) atTop (𝓝 (f s))) :
    ∀ x, Tendsto (fun n => C.bounded (a n) x) atTop (𝓝 (C.bounded f x)) :=
  C.strong_convergence f a (limitBound ha hb hl) (fun n => ⟨ha n, M, hb n⟩)
    ⟨M, hb⟩ (fun _ => Eventually.of_forall hl)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : SpectralMeasure.ProjectionValuedMeasure ℝ≥0 H} (C : BoundedRealization E)

theorem complexRealBound (hf : Measurable f) (hb : ∀ s, |f s| ≤ M) :
    ‖C.integral (fun s => (f s : ℂ))‖ ≤ M := by
  have h : ∀ s, ‖(f s : ℂ)‖ ≤ M := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb
  exact C.bound _ M ⟨Complex.measurable_ofReal.comp hf, M, h⟩
    ((abs_nonneg _).trans (hb 0)) h

theorem complexRealPointwise (ha : ∀ n, Measurable (a n)) (hb : ∀ n s, |a n s| ≤ M)
    (hl : ∀ s, Tendsto (fun n => a n s) atTop (𝓝 (f s))) :
    ∀ x, Tendsto (fun n => C.integral (fun s => (a n s : ℂ)) x) atTop
      (𝓝 (C.integral (fun s => (f s : ℂ)) x)) := by
  obtain ⟨hf, K, hk⟩ := limitBound ha hb hl
  have h : ∀ n s, ‖(a n s : ℂ)‖ ≤ M := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb
  refine RealNonnegativeSpectralCalculus.StrongConvergenceWork.bounded_strong_convergence
    C (fun s => (f s : ℂ)) (fun n s => (a n s : ℂ))
    ⟨Complex.measurable_ofReal.comp hf, K, ?_⟩
    (fun n => ⟨Complex.measurable_ofReal.comp (ha n), M, h n⟩) ⟨M, h⟩ ?_
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hk
  · exact fun _ => Eventually.of_forall fun s =>
      (Complex.continuous_ofReal.tendsto _).comp (hl s)

end Pointwise
end FourVolumes.EQ01.PositiveSpectrum
