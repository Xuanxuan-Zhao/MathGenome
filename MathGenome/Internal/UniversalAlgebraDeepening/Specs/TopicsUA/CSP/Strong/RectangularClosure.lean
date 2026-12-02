import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.RectangularClosureBlocks

/-! SA08 for weak multiple dividing restrictions of a compatible subdirect relation. -/

namespace TopicsUA.CSP.Strong.RectangularClosureSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)
open RectangularClosureBlocksSpec (rectangularClosure)

/-- A rectangular-closure witness in the selected product yields a tuple of the
original relation there, provided the parent product already has a tuple. -/
def rectangularClosureMultipleDividingRestrictions.{u, v} : Prop :=
  ∀ {n : ℕ} {A : Type u} {B : Type v} [Finite A] [Finite B]
    {M : Algebra (signature n) A} {N : Algebra (signature n) B}
    {R : Set (A × B)} {E C : Set A} {F D : Set B},
    AbsorptionSpec.compatible M N R → AbsorptionSpec.subdirect R →
    isStrong M () E → isStrong N () F →
    isWeakStep (M := M) () (.multiple .D) C E →
    isWeakStep (M := N) () (.multiple .D) D F →
    (R ∩ (E ×ˢ F)).Nonempty →
    (rectangularClosure R ∩ (C ×ˢ D)).Nonempty →
    (R ∩ (C ×ˢ D)).Nonempty

end TopicsUA.CSP.Strong.RectangularClosureSpec
