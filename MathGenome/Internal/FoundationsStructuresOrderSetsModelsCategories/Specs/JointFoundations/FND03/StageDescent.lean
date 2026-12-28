import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LiftResidue

namespace JointFoundations.FND03.Valued.Laws
universe u v

/-- It suffices that each element belongs to some finite stage of index one
with separable residue extension. Directedness is unnecessary. -/
def stage_descent : Prop :=
  ∀ {K : Type u} [Field K] {E : Type v} [Field E] {M : Type u} [Field M]
    [Algebra K E] [Algebra E M] [Algebra K M] [IsScalarTower K E M]
    {A : ValuationSubring K} {B : ValuationSubring E} {C : ValuationSubring M}
    (_ : IsValuedEmbedding A B (algebraMap K E))
    (j : IsValuedEmbedding B C (algebraMap E M)),
    Henselian A → Defectless A →
    (∀ z : E, ∃ S : IntermediateField K E, z ∈ S ∧ FiniteDimensional K S ∧
      ∃ i : IsValuedEmbedding A (B.comap S.val.toRingHom) (algebraMap K S),
        ramificationIndex i = 1 ∧
        (letI := (residueMap i).toAlgebra
         Algebra.IsSeparable (Residue A) (Residue (B.comap S.val.toRingHom)))) →
    FiniteDimensional E M → Immediate j → Function.Surjective (algebraMap E M)

end JointFoundations.FND03.Valued.Laws
