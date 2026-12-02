import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TransportFromPin

/-! V213, exclusion of a crucial linear table under uniform absorption. -/

namespace TopicsUA.CSP.AbsorptionExcludesLinearLossSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open Strong.StepsSpec (isStrong baStep centerStep)
open FailingStrongCapsSpec (Meets)
open CrucialInstanceSpec (crucialTable tableLinearType)

universe u v

/-- When a strong domain vector admits a solution, a coordinatewise weak
restriction of one common type, binary absorption or center, cannot make
a linear table crucial. -/
def noCrucialLinearTable : Prop :=
  ∀ {V : Type v} [Finite V] {D : V → Type u} [∀ j, Finite (D j)] [∀ j, Nonempty (D j)]
    {n : ℕ} (I : TableInstance D) (A : ∀ j, Algebra (signature n) (D j))
    (U C : ∀ j, Set (D j)),
    I.CompatibleSpec A → I.SubdirectSolutionsSpec →
    (∀ j, isStrong (A j) () (U j)) → Meets I.solutionsSpec U →
    ((∀ j, C j = U j ∨ baStep (A j) () (C j) (U j)) ∨
     (∀ j, C j = U j ∨ centerStep (A j) () (C j) (U j))) →
    ∀ k : I.Index, tableLinearType (I.table k) A → ¬ crucialTable I A C k

end TopicsUA.CSP.AbsorptionExcludesLinearLossSpec
