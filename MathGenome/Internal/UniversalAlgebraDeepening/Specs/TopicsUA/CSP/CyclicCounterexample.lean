import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicObstruction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CyclicRelationCriterion

/-! Independent specification for the smallest counterexample reduction of CS15. -/

namespace TopicsUA.CSP.CyclicCounterexampleSpec

open UniversalAlgebra

universe s u

variable {S : Signature.{s}} {A : Type u} {m p : ℕ}

/-- The chosen Taylor term satisfies the chosen identities in this algebra.
The coordinate differences of the two words are required in the theorem. -/
def satisfiesTaylorSystem (M : Algebra S A) (t : Term S (Fin m))
    (left right : Fin m → Fin m → Bool) : Prop :=
  Tame.TaylorIdentitySpec.idempotentTerm M t ∧
    ∀ i : Fin m, M.SatisfiesIdentity (t.rename (left i)) (t.rename (right i))

def hasCyclicTerm (M : Algebra S A) (p : ℕ) : Prop :=
  ∃ c : Term S (Fin p), OperationIdentitiesSpec.cyclic (fun a => c.eval M a)

/-- A counterexample yields a smallest one for the same signature and fixed
Taylor system. It is simple and has a cyclic obstruction with full projections. -/
def existsSmallestCyclicCounterexample : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {p m : ℕ}
    (M : Algebra S A) (t : Term S (Fin m)) (left right : Fin m → Fin m → Bool),
    p.Prime → Nat.card A < p → (∀ i, left i i ≠ right i i) →
    AbsorptionSpec.idempotentAlgebra M → satisfiesTaylorSystem M t left right →
    ¬ hasCyclicTerm M p →
    ∃ (B : Type u) (hFin : Finite B) (hNe : Nonempty B) (N : Algebra S B),
      Nat.card B ≤ Nat.card A ∧
      AbsorptionSpec.idempotentAlgebra N ∧ satisfiesTaylorSystem N t left right ∧
      ¬ hasCyclicTerm N p ∧
      (∀ {C : Type u} [Finite C] [Nonempty C] (P : Algebra S C),
        Nat.card C < Nat.card B → AbsorptionSpec.idempotentAlgebra P →
        satisfiesTaylorSystem P t left right → hasCyclicTerm P p) ∧
      (∀ {U : Set B} (hU : IsSubuniverse N U), U.Nonempty → U ≠ Set.univ →
        hasCyclicTerm hU.algebra p) ∧
      (∀ θ : Congruence N, Nat.card (Quotient θ.toSetoid) < Nat.card B →
        hasCyclicTerm θ.quotientAlgebra p) ∧
      @Algebra.IsSimple _ _ hNe N ∧
      ∃ R : Set (Fin p → B), @CyclicObstructionSpec.Obstruction _ _ _ N hFin R ∧
        (∀ i : Fin p, Function.Surjective (fun a : R => a.val i)) ∧
        (∀ h : 1 ≤ p, CyclicObstructionSpec.prefixSet R h = Set.univ)

end TopicsUA.CSP.CyclicCounterexampleSpec
