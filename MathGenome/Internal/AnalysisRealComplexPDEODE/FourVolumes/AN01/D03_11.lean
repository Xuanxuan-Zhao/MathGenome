import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.RealLittlewood
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbelInterior

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

theorem littlewoodReal (a : ℕ → ℝ) (S M : ℝ) (h : RealAbelHasSum a S)
    (hM : 0 ≤ M) (ha : ∀ n : ℕ, 1 ≤ n → -M ≤ (n : ℝ) * a n) :
    RealSeriesHasSum a S :=
  realLittlewood a S M h hM ha

private theorem projectedLimit (a : ℕ → ℂ) (S : ℂ) (M : ℝ)
    (h : ComplexAbelHasSum a S) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M / (n : ℝ))
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, |L z| ≤ ‖z‖) :
    Tendsto (fun N => L (complexPartialSum a N)) atTop (𝓝 (L S)) := by
  obtain ⟨A, hA, hlim⟩ := h
  have habel : RealAbelHasSum (fun n => L (a n)) (L S) := by
    refine ⟨fun r => L (A r), ?_, (L.continuous.tendsto S).comp hlim⟩
    intro r hr hr1
    apply (realSeriesHasSum_iff _ _).mpr
    have ht := (L.continuous.tendsto (A r)).comp
      ((complexSeriesHasSum_iff _ _).mp (hA r hr hr1))
    have hw (n : ℕ) : L (a n * (r : ℂ) ^ n) = L (a n) * r ^ n := by
      rw [mul_comm, ← Complex.ofReal_pow, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    simpa only [Function.comp_def, complexPartialSum, map_sum, hw] using! ht
  have lower (n : ℕ) (hn : 1 ≤ n) : -M ≤ (n : ℝ) * L (a n) := by
    have hp : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := (abs_le.mp ((hL (a n)).trans (ha n hn))).1
    rw [← neg_div] at hb
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hb
  simpa only [complexPartialSum, map_sum] using!
    (realSeriesHasSum_iff _ _).mp (littlewoodReal _ _ M habel hM lower)

theorem littlewoodComplex (a : ℕ → ℂ) (S : ℂ) (M : ℝ) (h : ComplexAbelHasSum a S)
    (hM : 0 ≤ M) (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ M / (n : ℝ)) :
    ComplexSeriesHasSum a S := by
  have hr := projectedLimit a S M h hM ha Complex.reCLM Complex.abs_re_le_norm
  have hi := projectedLimit a S M h hM ha Complex.imCLM Complex.abs_im_le_norm
  apply (complexSeriesHasSum_iff _ _).mpr
  simpa only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im] using
    hr.ofReal.add (hi.ofReal.mul_const Complex.I)

end FourVolumes.AN01
