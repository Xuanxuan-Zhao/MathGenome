import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

namespace ArithmeticShiftLaws.Specs

/-- The derivative estimate on the last (j) disjoint ordered bases of outward edges.
The cube has base vertex (x) and one vertex for each subset of its indexed edges. -/
def cubeDifferences : Prop :=
  ∀ d D : ℕ, 0 < d → 0 < D →
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : Fin d → ℝ) (edge : Fin (d * (D + 1)) → (Fin d → ℝ))
        (basis : Fin D → Module.Basis (Fin d) ℝ (Fin d → ℝ))
        (idx : Fin D → Fin d → Fin (d * (D + 1))),
        Function.Injective (Function.uncurry idx) →
        (∀ b i, basis b i = edge (idx b i)) →
        (∀ a b : Fin D, a < b → ∀ i q, |(basis a).repr (basis b i) q| ≤ 1) →
        ∀ (P : MvPolynomial (Fin d) ℂ), P.totalDegree ≤ D →
          ∀ (j : ℕ), 0 < j → ∀ hj : j ≤ D, ∀ u : Fin j → Fin d,
            let f := fun y : Fin d → ℝ => MvPolynomial.eval (fun i => (y i : ℂ)) P
            let M := (Finset.univ.powerset : Finset (Finset (Fin (d * (D + 1))))).sup'
              (by simp) (fun s => ‖f (x + ∑ i ∈ s, edge i)‖)
            ‖iteratedFDeriv ℝ j f x
              (fun i : Fin j => basis ⟨D - j + i.val, by omega⟩ (u i))‖ ≤ C * M

end ArithmeticShiftLaws.Specs
