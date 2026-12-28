import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.StrictData

namespace Specs.JointFoundations.FND08

universe u v w

/-- Scalar extension with its canonical strict comparison and the invariant
equalizer are inverse, with unit given by tensoring with one and counit by
scalar multiplication. The target datum is StrictModuleDatum. -/
def faithfullyFlatModuleDescentType : Prop :=
  EffectiveModuleDescentSpec.Effective.{u,v,w}

/-- Degreewise extension and descent on unbounded cochains with StrictComplexDatum,
including detection of underlying quasi-isomorphisms and compatibility of both
directions of the equivalence with localization. -/
def faithfullyFlatComplexDescentType : Prop :=
  StrictComplexDescentSpec.Effective.{u,v,w}

end Specs.JointFoundations.FND08
