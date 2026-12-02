import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic

/-! The zero slice of a preserved relation with one extra prime-field coordinate. -/

namespace TopicsUA.CSP.Affine.ExtraCoordinateGraphSpec

open scoped BigOperators

/-- A missing zero above a parameter forces the zero slice to be empty or an
affine hyperplane. The equation of a nonempty slice belongs to the block of
the same prime as the extra coordinate. -/
def zeroSliceEmptyOrCodimensionOne : Prop :=
  ∀ {m p : ℕ} [Fact (Nat.Prime p)] (P : PrimeLinearSpace m)
    (R : Set (P.Point × ZMod p)),
    p ∣ m - 1 →
    R.Nonempty →
    (∀ a : Fin m → P.Point × ZMod p, (∀ i, a i ∈ R) →
      (BasicSpec.sumInputs P.toPrimeSpace (fun i => (a i).1), ∑ i, (a i).2) ∈ R) →
    (∀ x : P.Point, ∃ c : ZMod p, (x, c) ∈ R) →
    (∃ x : P.Point, (x, 0) ∉ R) →
    let S : Set P.Point := {x | (x, 0) ∈ R}
    S = ∅ ∨
      (BasicSpec.isAffineOfCodimension S 1 ∧
        ∃ (q : P.primes) (_hq : q.val = p)
          (f : P.Block q →ₗ[P.Scalar q] P.Scalar q) (hf : f ≠ 0) (b : P.Scalar q),
          BasicSpec.equationPoints (Equation.linear q f hf b) = S)

end TopicsUA.CSP.Affine.ExtraCoordinateGraphSpec
