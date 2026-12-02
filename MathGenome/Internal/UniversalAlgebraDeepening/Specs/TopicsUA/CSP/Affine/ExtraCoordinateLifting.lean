import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Affine.Basic

/-! The instance application of the extra-coordinate lemma. -/

namespace TopicsUA.CSP.Affine.ExtraCoordinateLiftingSpec

open UniversalAlgebra
open scoped BigOperators

universe u v

/-- A strict compatible enlargement with an additional prime-field coordinate
forces the original lifting set of a minimally deficient linked instance to be
empty or a hyperplane. In the latter case the equation uses the extra prime. -/
def liftingSetEmptyOrCodimensionOne : Prop :=
  ∀ {m p : ℕ} [Fact (Nat.Prime p)] {V : Type v} {D : V → Type u}
    [∀ x, Finite (D x)] {A : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily A) (I : TableInstance D) (k : I.Index)
    (R : Set (ScopeTuple D (I.table k).scope × ZMod p)),
    I.LinkedSpec →
    I.CompatibleSpec A →
    BasicSpec.minimallyDeficient F I →
    AbsorptionSpec.compatible (Algebra.pi fun i : (I.table k).scope => A i.val)
      (OperationIdentitiesSpec.algebra fun a : Fin m → ZMod p => ∑ i, a i) R →
    (I.table k).rows ⊂ Prod.fst '' R →
    (∀ r : ScopeTuple D (I.table k).scope, (r, 0) ∈ R ↔ r ∈ (I.table k).rows) →
    BasicSpec.liftingSet F I = ∅ ∨
      (BasicSpec.isAffineOfCodimension (BasicSpec.liftingSet F I) 1 ∧
        ∃ (q : F.space.primes) (_hq : q.val = p)
          (f : F.space.Block q →ₗ[F.space.Scalar q] F.space.Scalar q)
          (hf : f ≠ 0) (b : F.space.Scalar q),
          BasicSpec.equationPoints (Equation.linear q f hf b) = BasicSpec.liftingSet F I)

end TopicsUA.CSP.Affine.ExtraCoordinateLiftingSpec
