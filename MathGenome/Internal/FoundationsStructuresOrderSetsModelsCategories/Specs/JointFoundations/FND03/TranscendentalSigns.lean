import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AlgebraicValues

namespace JointFoundations.FND03.Valued.Laws
open Polynomial
universe u v w

def transcendentalSigns : Prop :=
  ∀ {A : Type u} {K : Type v} {B : Type w} [Field A] [Field K] [Field B]
    [Algebra A K] [IsAlgClosed A] [IsAlgClosed B]
    (V : ValuationSubring A) (W : ValuationSubring K) (U : ValuationSubring B)
    [Nontrivial (Gamma U)] (j : A →+* B),
    IsValuedEmbedding V W (algebraMap A K) → IsValuedEmbedding V U j →
    ∀ a : K, Transcendental A a → ∀ P : Finset A[X], ∃ b : B,
      ∀ p ∈ P, ∀ q ∈ P,
        (p.eval₂ (algebraMap A K) a = q.eval₂ (algebraMap A K) a ↔
          p.eval₂ j b = q.eval₂ j b) ∧
        (Divides W (p.eval₂ (algebraMap A K) a) (q.eval₂ (algebraMap A K) a) ↔
          Divides U (p.eval₂ j b) (q.eval₂ j b))

end JointFoundations.FND03.Valued.Laws
