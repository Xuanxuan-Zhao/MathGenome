import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Filter
open scoped BigOperators

namespace Specs.OrdinaryV89.ApComplexLimits

/-- A locally uniform limit on an open set is holomorphic, and the derivatives
of every order converge locally uniformly to the corresponding derivatives. -/
def holomorphicLimit : Prop :=
  ∀ (U : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsOpen U →
    (∀ n, DifferentiableOn ℂ (F n) U) →
    TendstoLocallyUniformlyOn F f atTop U →
    DifferentiableOn ℂ f U ∧
      ∀ k : ℕ,
        TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n))
          (iteratedDeriv k f) atTop U

/-- Termwise differentiation of a locally uniformly convergent holomorphic series.
The series and its derivatives are interpreted through their ordered partial sums. -/
def termwiseDifferentiation : Prop :=
  ∀ (U : Set ℂ) (u : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsOpen U →
    (∀ j, DifferentiableOn ℂ (u j) U) →
    TendstoLocallyUniformlyOn (fun n z => ∑ j ∈ Finset.range n, u j z) f atTop U →
    DifferentiableOn ℂ f U ∧
      ∀ k : ℕ,
        TendstoLocallyUniformlyOn (fun n z => ∑ j ∈ Finset.range n, iteratedDeriv k (u j) z)
          (iteratedDeriv k f) atTop U

end Specs.OrdinaryV89.ApComplexLimits
