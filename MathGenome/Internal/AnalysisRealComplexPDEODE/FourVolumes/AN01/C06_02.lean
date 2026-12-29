import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series
import MathGenome.SingleVariableAnalysis.FunctionSeries

open Filter SingleVariableAnalysis SingleVariableAnalysis.Riemann
open scoped Topology

namespace FourVolumes.AN01

theorem uniformIntegration :
  ∀ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) {a b : ℝ}, a ≤ b →
    (hF : ∀ n, RealIntegrable (F n) a b) →
    RealUniformConverges (fun n (x : Set.Icc a b) => F n x) (fun x => f x) →
    ∃ hf : RealIntegrable f a b,
      (∀ n, |realIntegral f hf - realIntegral (F n) (hF n)| ≤
        (b - a) * sSup ((fun x => |f x - F n x|) '' Set.Icc a b)) ∧
      Tendsto (fun n => (b - a) * sSup ((fun x => |f x - F n x|) '' Set.Icc a b))
        atTop (𝓝 0) ∧
      Tendsto (fun n => realIntegral (F n) (hF n)) atTop (𝓝 (realIntegral f hf)) := by
  intro F f a b hab hF h
  obtain ⟨hf, _, bound, err, lim⟩ := real_uniform_integration F f hab hF h
  simp only [Real.norm_eq_abs] at bound err
  exact ⟨hf, bound, err, lim⟩

theorem termwiseIntegration :
  ∀ (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) {a b : ℝ}, a ≤ b →
    (hu : ∀ n, RealIntegrable (u n) a b) →
    RealFunctionSeriesUniformHasSum (fun n (x : Set.Icc a b) => u n x) (fun x => f x) →
    ∃ (hf : RealIntegrable f a b) (hS : ∀ N, RealIntegrable (realFunctionPartialSum u N) a b),
      (∀ N, realIntegral (realFunctionPartialSum u N) (hS N) =
        realPartialSum (fun n => realIntegral (u n) (hu n)) N) ∧
      (∀ N, |realIntegral f hf - realIntegral (realFunctionPartialSum u N) (hS N)| ≤
        (b - a) * sSup ((fun x => |f x - realFunctionPartialSum u N x|) '' Set.Icc a b)) ∧
      Tendsto (fun N => (b - a) *
        sSup ((fun x => |f x - realFunctionPartialSum u N x|) '' Set.Icc a b)) atTop (𝓝 0) ∧
      Tendsto (fun N => realIntegral (realFunctionPartialSum u N) (hS N))
        atTop (𝓝 (realIntegral f hf)) ∧
      RealSeriesHasSum (fun n => realIntegral (u n) (hu n)) (realIntegral f hf) := by
  intro u f a b hab hu h
  have finite : ∀ N, ∃ hN : RealIntegrable (realFunctionPartialSum u N) a b,
      realIntegral _ hN = realPartialSum (fun n => realIntegral (u n) (hu n)) N :=
    fun N => real_sum_range_value u hab hu (N + 1)
  choose hS hId using finite
  obtain ⟨hf, bound, err, lim⟩ := uniformIntegration (realFunctionPartialSum u) f hab hS h
  refine ⟨hf, hS, hId, bound, err, lim, ?_⟩
  exact (realSeriesHasSum_iff _ _).2 (lim.congr hId)

end FourVolumes.AN01
