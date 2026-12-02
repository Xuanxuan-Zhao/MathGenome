import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The mixed-witness case for two individual dividing blocks in SA08. -/

namespace TopicsUA.CSP.Strong.RectangularClosureBlocksSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

/-- The rectangular closure joins left and right vertices in the same component
of the bipartite value graph. -/
def rectangularClosure {A : Type u} {B : Type v} (R : Set (A × B)) : Set (A × B) :=
  {p | (AbsorptionSpec.bipartiteGraph R).Reachable (.inl p.1) (.inr p.2)}

/-- Two feasible mixed products and a rectangular-closure witness suffice
for a common tuple of the selected dividing blocks in the original relation. -/
def rectangularClosureSingleBlocks.{u, v} : Prop :=
  ∀ {n : ℕ} {A : Type u} {B : Type v} [Finite A] [Finite B]
    {M : Algebra (signature n) A} {N : Algebra (signature n) B}
    {R : Set (A × B)} {E C : Set A} {F D : Set B}
    {σ : Congruence M} {τ : Congruence N},
    AbsorptionSpec.compatible M N R → AbsorptionSpec.subdirect R →
    isStrong M () E → isStrong N () F →
    dividingStep () .D σ C E → dividingStep () .D τ D F →
    (R ∩ (C ×ˢ F)).Nonempty → (R ∩ (E ×ˢ D)).Nonempty →
    (rectangularClosure R ∩ (C ×ˢ D)).Nonempty →
    (R ∩ (C ×ˢ D)).Nonempty

end TopicsUA.CSP.Strong.RectangularClosureBlocksSpec
