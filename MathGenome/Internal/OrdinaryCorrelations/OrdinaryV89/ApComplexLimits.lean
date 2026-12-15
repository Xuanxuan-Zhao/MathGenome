import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Filter
open scoped BigOperators

namespace OrdinaryV89.ApComplexLimits

/-- A locally uniform limit of holomorphic functions is holomorphic, and
its derivatives are the locally uniform limits of the corresponding derivatives. -/
theorem holomorphicLimit (U : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U ∧
      ∀ k : ℕ,
        TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n))
          (iteratedDeriv k f) atTop U := by
  refine ⟨h.differentiableOn (Eventually.of_forall hF) hU, ?_⟩
  have derivatives (k : ℕ) :
      (∀ n, DifferentiableOn ℂ (iteratedDeriv k (F n)) U) ∧
        TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n))
          (iteratedDeriv k f) atTop U := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using And.intro hF h
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ⟨fun n => (ih.1 n).deriv hU,
        ih.2.deriv (Eventually.of_forall ih.1) hU⟩
  exact fun k => (derivatives k).2

/-- The ordered partial sums of each differentiated series converge locally
uniformly to the corresponding derivative of the holomorphic sum. -/
theorem termwiseDifferentiation (U : Set ℂ) (u : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hU : IsOpen U) (hu : ∀ j, DifferentiableOn ℂ (u j) U)
    (h : TendstoLocallyUniformlyOn (fun n z => ∑ j ∈ Finset.range n, u j z) f atTop U) :
    DifferentiableOn ℂ f U ∧
      ∀ k : ℕ,
        TendstoLocallyUniformlyOn (fun n z => ∑ j ∈ Finset.range n, iteratedDeriv k (u j) z)
          (iteratedDeriv k f) atTop U := by
  have partialSums := holomorphicLimit U _ f hU
    (fun n => DifferentiableOn.fun_sum fun j _ => hu j) h
  refine ⟨partialSums.1, fun k => (partialSums.2 k).congr ?_⟩
  intro n z hz
  exact iteratedDeriv_fun_sum fun j _ => ((hu j).analyticAt (hU.mem_nhds hz)).contDiffAt

end OrdinaryV89.ApComplexLimits
