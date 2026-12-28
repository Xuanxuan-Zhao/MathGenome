import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedSyntax
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SortedTransport
import Mathlib.Algebra.Field.Subfield.Basic

namespace JointFoundations.FND03.Valued
open Cardinal Sorted
universe u v w k

/-- Side data are specified on representatives, allowing restriction from a larger field.
The local embeddings force compatibility and the embedding laws on both sides. -/
def diagramEmbeddingType : Prop :=
  ∀ {K : Type u} {E : Type v} [Field K] [Field E]
    (A : ValuationSubring K) (B : ValuationSubring E)
    (κ : Cardinal.{k}), ℵ₀ ≤ κ → HasCardinalLT K κ →
    Saturated (ValuedSyntax.threeSorted B) κ →
    ∀ (S : Subfield K) (e : S →+* E)
      (g : K → WithTop (Gamma B)) (r : K → Residue B),
    (∀ t : Finset K, let F := Subfield.closure ((S : Set K) ∪ (t : Set K))
      ∃ f : F →+* E,
        (∀ x : F, ∀ a : S, (x : K) = a → f x = e a) ∧
        (∀ x y : F, Divides A x y ↔ Divides B (f x) (f y)) ∧
        (∀ x : F, value B (f x) = g x ∧ residue B (f x) = r x)) →
    ∃ f : K →+* E, IsValuedEmbedding A B f ∧ (∀ a : S, f a = e a) ∧
      ∀ x, value B (f x) = g x ∧ residue B (f x) = r x

/-- In an immediate extension two valued embeddings agreeing over the base
must induce identical side maps. -/
def immediateSidesType : Prop :=
  ∀ {K : Type u} {D : Type w} {E : Type v} [Field K] [Field D] [Field E]
    {A : ValuationSubring K} {C : ValuationSubring D} {B : ValuationSubring E}
    {i : K →+* D} (hi : IsValuedEmbedding A C i), Immediate hi →
    ∀ {f h : D →+* E} (hf : IsValuedEmbedding C B f) (hh : IsValuedEmbedding C B h),
    f.comp i = h.comp i → valueMap hf = valueMap hh ∧ residueMap hf = residueMap hh
end JointFoundations.FND03.Valued
