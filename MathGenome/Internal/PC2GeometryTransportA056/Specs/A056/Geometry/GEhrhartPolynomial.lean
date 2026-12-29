import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GRemainderCounts
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs

noncomputable section
open A056.GLattice Polynomial
namespace A056.Geometry.HalfOpen

/-- The factors are indexed by i+1 for i from zero to d-1. -/
def ehrhartSum {d : ℕ} (a : Fin (d+1) → ℕ) : Polynomial ℚ :=
  ∑ h, C ((a h : ℚ) / d.factorial) *
    ∏ i ∈ Finset.range d, (X + C ((i : ℚ) + 1 - h.val))

def ehrhartPolynomialType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ Q : Set (E d), IsPolytope Q → Q.Nonempty → affineDim Q = d →
    (∀ x ∈ Q.extremePoints ℝ, ∀ j, ∃ n : ℤ, x j = n) →
    ∃ (D : Set (Set (E d))) (b : MaxCell D → Frame d) (u : E d × ℝ),
      IsTriangulation D Q ∧ (∀ S, unitFrame (b S)) ∧
      partition D b u (cone Q) ∧ partition D b (-u) (interior (cone Q)) ∧
      (∀ h : ℕ, Finite (remainders b u h)) ∧
      let a := fun h : Fin (d+1) => Nat.card (remainders b u h.val)
      let p := ehrhartSum a
      p.natDegree ≤ d ∧ p.coeff d = (∑ h, (a h : ℚ)) / d.factorial ∧
      (∀ k : ℕ, p.eval (k : ℚ) =
        ((((fun x => (k : ℝ) • x) '' Q) ∩ integerGrid).ncard : ℚ)) ∧
      (∀ k : ℕ, 0 < k → (-1 : ℚ)^d * p.eval (-(k : ℚ)) =
        ((interior ((fun x => (k : ℝ) • x) '' Q) ∩ integerGrid).ncard : ℚ))

end A056.Geometry.HalfOpen
