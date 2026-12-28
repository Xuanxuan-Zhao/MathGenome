import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TranscendentalSigns
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RealizeTypes
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace JointFoundations.FND03.Valued.Laws
open ValuedSyntax FirstOrder FirstOrder.Language Cardinal
universe u v w z

/-- Left variables name parameters, the unique right variable is the point. -/
def transcendentalExtension : Prop :=
  ∀ {A : Type u} {K : Type v} {B : Type w} [Field A] [Field K] [Field B]
    [Algebra A K] [IsAlgClosed A] [IsAlgClosed B]
    (V : ValuationSubring A) (W : ValuationSubring K) (U : ValuationSubring B)
    [Nontrivial (Gamma U)] (j : A →+* B),
    IsValuedEmbedding V W (algebraMap A K) → IsValuedEmbedding V U j →
    ∀ a : K, Transcendental A a →
    letI := divStructure W
    letI := divStructure U
    (∀ s : Finset (divLanguage.Formula (A ⊕ Fin 1)), (∀ φ ∈ s, φ.IsQF) →
      ∃ b : B, ∀ φ ∈ s,
        φ.Realize (Sum.elim (algebraMap A K) (fun _ => a)) ↔
        φ.Realize (Sum.elim j (fun _ => b))) ∧
    (∀ κ : Cardinal.{z}, lift.{z} (#A) < lift.{u} κ → ℵ₀ < κ →
      Specs.JointFoundations.FND03.IsSaturated_value divLanguage B κ →
      let E := IntermediateField.adjoin A ({a} : Set K)
      ∃ f : E →+* B, (∀ c : A, f (algebraMap A E c) = j c) ∧
        ∀ x y : E, Divides W (x : K) (y : K) ↔ Divides U (f x) (f y))

end JointFoundations.FND03.Valued.Laws
