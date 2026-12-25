import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeApprox

open Set MvPolynomial

namespace Specs.JointGeometry.SeparatingHeight

open RealAffine RelativeApprox

/-- Separation of the compact branch by a regular height, with interpolation
on the preserved algebraic subset and ambient first derivative control. -/
def SeparatingHeightStatement : Prop :=
  ∀ {n : ℕ} {Z S P : Set (Point n)} (height : Point n →L[ℝ] ℝ),
    isAlgebraic Z → S ⊆ Z → IsCompact S → IsClosed (Z \ S) →
    P ⊆ S → IsCompact P → isAlgebraic P → isNonsingular P →
    (∀ x ∈ P, height x = 0) →
    ∀ ε : ℝ, 0 < ε →
      ∃ p d : Poly n, p ∈ vanishingIdeal P ∧ (∀ x, 0 < eval x d) ∧
        (∀ x ∈ Z \ S, 0 < eval x p / eval x d) ∧
        C1Close S ε (fun x => eval x p / eval x d) height

end Specs.JointGeometry.SeparatingHeight
