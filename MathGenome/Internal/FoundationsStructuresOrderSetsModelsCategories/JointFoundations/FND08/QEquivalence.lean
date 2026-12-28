import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.QEquivalence

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08
universe u

variable {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

abbrev IsEquivalenceEdge {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
  Specs.JointFoundations.FND08.IsEquivalenceEdge e

abbrev IsNaturalEquivalence (F G : X ⟶ Y) (H : X ⊗ Δ[1] ⟶ Y) : Prop :=
  Specs.JointFoundations.FND08.IsNaturalEquivalence F G H

abbrev NaturalEquivalence (F G : X ⟶ Y) : Prop :=
  Specs.JointFoundations.FND08.NaturalEquivalence F G

abbrev CategoricalEquivalence (F : X ⟶ Y) : Prop :=
  Specs.JointFoundations.FND08.CategoricalEquivalence F

abbrev IsIsofibration (p : X ⟶ Y) : Prop :=
  Specs.JointFoundations.FND08.IsIsofibration p

end JointFoundations.FND08
