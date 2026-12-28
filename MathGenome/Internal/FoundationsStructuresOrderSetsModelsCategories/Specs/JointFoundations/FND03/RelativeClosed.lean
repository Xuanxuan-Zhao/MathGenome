import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeDisjoint

namespace JointFoundations.FND03.Valued.Laws
universe u v

def relative_closed : Prop :=
  ∀ {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
    {A : ValuationSubring E} {V : ValuationSubring M}
    (i : IsValuedEmbedding A V (algebraMap E M))
    (p : ℕ) [Fact p.Prime] [CharP (Residue V) p], Tame V →
    (∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) →
    letI := (residueMap i).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue V) →
    Tame A ∧ Function.Surjective (residueMap i) ∧
    (∀ q : Gamma V ⧸ (valueHom i).range, ∀ n : ℕ, 0 < n → n • q = 0 → q = 0) ∧
    ((∀ q : Gamma V ⧸ (valueHom i).range, ∃ n : ℕ, 0 < n ∧ n • q = 0) → Immediate i)

end JointFoundations.FND03.Valued.Laws
