import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDefs

universe w
namespace JointFoundations.FND02

abbrev transitiveTarget := @Core.transitiveTarget
abbrev elementaryInstance := @Core.elementaryInstance
abbrev setRestrictionAt := @Core.setRestrictionAt
abbrev classEmbedding := @Core.classEmbedding
abbrev criticalPoint := @Core.criticalPoint
abbrev definesClassMap := @Core.definesClassMap
abbrev definableClassEmbedding := @Core.definableClassEmbedding

variable {V : Type w} [Nonempty V] {E : V → V → Prop} {M : Set V} {j : V → M}

/-- The atomic instances suffice for preservation and reflection of membership
and injectivity. No definability of the embedding is used. -/
theorem classMap_mem (h : elementaryInstance E M j (mem (0 : Fin 2) 1))
    (x y : V) : E x y ↔ E (j x).val (j y).val :=
  h (fun i => if i = 0 then x else y)

theorem classMap_injective (h : elementaryInstance E M j (eq (0 : Fin 2) 1)) :
    Function.Injective j := by
  intro x y hxy
  exact (h (fun i => if i = 0 then x else y)).mpr hxy

end JointFoundations.FND02
