import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_04_Family
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Specs.JointGeometry.Groebner

open MvPolynomial

universe u v

/-- The output degree bound and the monomial count for the basis representation.
The support counts the nonzero coefficient slots. A dense representation can
index all its slots by the monomials of degree at most the bound. -/
def groebnerOutputDegreeBoundType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (S : Set (MvPolynomial (Fin n) K)) (d : ℕ),
    2 ≤ n → 1 ≤ d → Ideal.span S = I → (∀ f ∈ S, f.totalDegree ≤ d) →
    let B := ⌈2 * ((d : ℝ) ^ 2 / 2 + d) ^ (2 ^ (n - 1) : ℕ)⌉₊
    let N := Nat.choose (n + B) n
    ∃ G : List (MvPolynomial (Fin n) K),
      isGroebnerBasisValue m I G ∧
      (G.map m.degree).Nodup ∧ G.length ≤ N ∧
      ∀ g ∈ G, g.totalDegree ≤ B ∧ g.support.card ≤ N

end Specs.JointGeometry.Groebner
