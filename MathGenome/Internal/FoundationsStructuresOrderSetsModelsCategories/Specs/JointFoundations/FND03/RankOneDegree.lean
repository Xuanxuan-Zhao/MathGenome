import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoordinateMaximal

namespace JointFoundations.FND03.Valued.Laws
universe u v

def rankOneDegree : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K]
    {F H : Type v} [Field F] [Field H] [Algebra K F] [Algebra F H]
    {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ),
    Nat.Prime p → CharP (Residue B) p → valuationRank B = 1 →
    ValuedFunctionField i → Algebra.trdeg K F = 1 → NoTranscendenceDefect i →
    ∀ h : IsHenselization.{v,v,v} B C,
      letI := ((algebraMap F H).comp (algebraMap K F)).toAlgebra
      let k : IsValuedEmbedding A C (algebraMap K H) := fun x y => (i x y).trans (h.2.1 _ _)
      (∃ t : H, ValueCoordinate k p t ∨ ResidueCoordinate k p t) ∧
      (∀ {L : Type v} [Field L] [Algebra H L] {D : ValuationSubring L}
        (j : IsValuedEmbedding C D (algebraMap H L)), FiniteDimensional H L →
        letI := ((algebraMap H L).comp (algebraMap K H)).toAlgebra
        let l : IsValuedEmbedding A D (algebraMap K L) := fun x y => (k x y).trans (j _ _)
        ∃ t : L, ValueCoordinate l p t ∨ ResidueCoordinate l p t) ∧
      Defectless C

end JointFoundations.FND03.Valued.Laws
