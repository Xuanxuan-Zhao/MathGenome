import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Powerset

open scoped BigOperators

namespace ArithmeticShiftLaws.Specs

/-- Uniform Euclidean operator norm estimates at every vertex of an additive cube,
and uniqueness of a polynomial whose maximum modulus on the vertices is zero. -/
def cubeInterpolation : Prop :=
  ∀ d D : ℕ, 0 < d → 0 < D →
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℝ), 0 < s →
        ∀ (x₀ : EuclideanSpace ℝ (Fin d))
          (edge : Fin (d * (D + 1)) → EuclideanSpace ℝ (Fin d)),
          (∀ idx : Fin d ↪ Fin (d * (D + 1)),
            LinearIndependent ℝ (fun i => edge (idx i)) ∧
            Metric.ball 0 s ⊆
              convexHull ℝ (Set.range (fun i => edge (idx i)) ∪
                Set.range (fun i => -edge (idx i)))) →
          ∀ (P : MvPolynomial (Fin d) ℂ), P.totalDegree ≤ D →
            let f := fun y : EuclideanSpace ℝ (Fin d) =>
              MvPolynomial.eval (fun i => (y i : ℂ)) P
            let vertex := fun t : Finset (Fin (d * (D + 1))) => x₀ + ∑ i ∈ t, edge i
            let M := (Finset.univ.powerset : Finset (Finset (Fin (d * (D + 1))))).sup'
              (by simp) (fun t => ‖f (vertex t)‖)
            (∀ t j, 0 < j → j ≤ D →
              ‖iteratedFDeriv ℝ j f (vertex t)‖ ≤ C * s⁻¹ ^ j * M) ∧
            (M = 0 → P = 0)

end ArithmeticShiftLaws.Specs
