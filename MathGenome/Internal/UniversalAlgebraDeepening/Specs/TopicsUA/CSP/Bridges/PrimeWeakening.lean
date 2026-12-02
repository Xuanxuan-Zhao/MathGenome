import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Bridges.WitnessAtCover
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Instances.Walks

/-! The row congruence and the one-coordinate prime weakening of a rectangular table. -/

namespace TopicsUA.CSP.Bridges.PrimeWeakeningSpec

open UniversalAlgebra

universe s u v

/-- The condition on fibers over suffixes is equivalent to DB04 rectangularity. -/
def rectangularAtIffFibersType : Prop :=
  ∀ {V : Type v} {D : V → Type u} (T : Table D) (i : T.scope),
    T.RectangularAtSpec i ↔
      ∀ (c d : ∀ j : {j : T.scope // j ≠ i}, D j.val.val),
        (∃ a, c ∈ T.rowSpec i a ∧ d ∈ T.rowSpec i a) →
        {b | c ∈ T.rowSpec i b} = {b | d ∈ T.rowSpec i b}

/-- Full projection at the chosen coordinate suffices for its row congruence.
For each nonempty fiber, any member gives a representative of the entire class. -/
def rowCongruenceOfFullProjectionType : Prop :=
  ∀ {V : Type v} {D : V → Type u} {S : UniversalAlgebra.Signature.{s}}
    (T : Table D) (i : T.scope) (A : ∀ x, Algebra S (D x)),
    T.CompatibleSpec A →
    T.unarySpec i = Set.univ →
    T.RectangularAtSpec i →
    ∃ σ : Congruence (A i.val),
      (∀ a b, σ a b ↔ T.sameColumnSpec i a b) ∧
      ∀ c a, c ∈ T.rowSpec i a → ∀ b, c ∈ T.rowSpec i b ↔ σ a b

/-- The bridge hypotheses concern the congruence of sharing a suffix.
The extra coordinate carries the arity-`m` sum operation on the prime field. -/
def primeWeakeningType : Prop :=
  ∀ {V : Type v} {D : V → Type u} [∀ x, Finite (D x)] {m : ℕ}
    (T : Table D) (i : T.scope) (w : ∀ x, (Fin m → D x) → D x)
    (σ : Congruence (OperationIdentitiesSpec.algebra (w i.val)))
    (R : Set ((D i.val × D i.val) × (D i.val × D i.val))),
    let A := fun x => OperationIdentitiesSpec.algebra (w x)
    3 ≤ m →
    (∀ j : T.scope, OperationIdentitiesSpec.specialWNU (w j.val)) →
    T.CompatibleSpec A →
    T.unarySpec i = Set.univ →
    T.RectangularAtSpec i →
    (∀ a b, σ a b ↔ T.sameColumnSpec i a b) →
    Spec.IsIrreducible σ →
    Spec.IsBridge σ σ R →
    Spec.HasFullDiagonal R →
    ∃ p : ℕ, p.Prime ∧ p ∣ (m - 1) ∧
      let F := OperationIdentitiesSpec.algebra (fun z : Fin m → ZMod p => ∑ k, z k)
      ∃ Q' : Set (ScopeTuple D T.scope × ZMod p),
        AbsorptionSpec.compatible (Algebra.pi (fun j : T.scope => A j.val)) F Q' ∧
        T.StrictWeakeningSpec A (Spec.leftProjection Q') ∧
        ∀ r, (r, 0) ∈ Q' ↔ r ∈ T.rows

end TopicsUA.CSP.Bridges.PrimeWeakeningSpec
