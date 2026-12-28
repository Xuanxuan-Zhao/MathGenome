import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.AlgebraicTower

namespace JointFoundations.FND01

universe u v w

theorem finiteDimensional_adjoin_of_algebraic
    (F : Type u) (E : Type w) [Field F] [Field E] [Algebra F E]
    (S : Set E) (hS : S.Finite) (h : ∀ x ∈ S, IsAlgebraic F x) :
    FiniteDimensional F (IntermediateField.adjoin F S) := by
  let : Finite S := hS.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x hx => (h x hx).isIntegral

theorem isAlgebraic_of_tower
    (F : Type u) (L : Type v) (E : Type w) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    [Algebra.IsAlgebraic F L] (x : E) (hx : IsAlgebraic L x) : IsAlgebraic F x :=
  hx.restrictScalars F

theorem algebraic_extension_trans
    (F : Type u) (L : Type v) (E : Type w) [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic L E] : Algebra.IsAlgebraic F E :=
  Algebra.IsAlgebraic.trans F L E

end JointFoundations.FND01
