import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeDisjoint

namespace JointFoundations.FND03.Valued.Laws
universe u v

def relative_sides : Prop :=
  ∀ {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
    {A : ValuationSubring E} {V : ValuationSubring M}
    (i : IsValuedEmbedding A V (algebraMap E M))
    (p : ℕ) [Fact p.Prime] [CharP (Residue V) p], Tame V →
    (∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) →
    letI := (residueMap i).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue V) →
    PerfectField (Residue A) ∧ Function.Surjective (residueMap i) ∧
    (∀ g : Gamma A, ∃ a : Gamma A, p • a = g) ∧
    ∀ q : Gamma V ⧸ (valueHom i).range, ∀ n : ℕ, 0 < n → n • q = 0 → q = 0

end JointFoundations.FND03.Valued.Laws
