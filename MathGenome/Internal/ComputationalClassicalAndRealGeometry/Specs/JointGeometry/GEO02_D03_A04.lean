import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_WordDefs
import Mathlib.Algebra.MvPolynomial.Degrees

namespace Specs.JointGeometry.MonomialReplacement

open WordDefs

universe u

/-- The rule ideal detects joining by reversible commutative word replacements. -/
def MembershipType : Prop :=
  ∀ {σ : Type u} (rules : List (Word σ × Word σ)) (x y : Word σ),
    binomial (x, y) ∈ ruleIdeal rules ↔ Joined rules x y

/-- A bounded-degree representation gives a path of bounded word length. -/
def BoundedPathType : Prop :=
  ∀ {σ : Type u} (rules : List (Word σ × Word σ)) (x y : Word σ) (D d : ℕ)
    (h : Fin rules.length → MvPolynomial σ ℚ),
    (∀ r ∈ rules, length r.1 ≤ d ∧ length r.2 ≤ d) →
    (∀ j, (h j).totalDegree ≤ D) →
    binomial (x, y) = ∑ j, h j * binomial (rules.get j) →
    x ≠ y →
    ∃ vertices, Path rules x y vertices ∧ ∀ w ∈ vertices, length w ≤ D + d

end Specs.JointGeometry.MonomialReplacement
