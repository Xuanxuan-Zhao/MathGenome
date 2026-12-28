import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField

namespace JointFoundations.FND01.OrderedField

-- Use the shared predicates directly so downstream Specs and proofs agree.
abbrev HasSuprema := @JointFoundations.FND01.HasSuprema
abbrev NaturalsUnbounded := @JointFoundations.FND01.NaturalsUnbounded
abbrev FieldCauchy := @JointFoundations.FND01.FieldCauchy
abbrev FieldConverges := @JointFoundations.FND01.FieldConverges

example {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (x : F) :
    |x| = max x (-x) := by rfl

end JointFoundations.FND01.OrderedField
