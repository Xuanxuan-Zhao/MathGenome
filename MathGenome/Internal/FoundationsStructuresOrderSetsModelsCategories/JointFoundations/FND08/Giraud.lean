import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Giraud

open CategoryTheory

namespace JointFoundations.FND08

/-- FND08-D03-04 (ii), a left exact reflection of a presheaf category. -/
abbrev GiraudReflective.{w,v,u} (E : Type u) [Category.{v} E] : Prop :=
  Specs.JointFoundations.FND08.GiraudReflective.{w,v,u} E

/-- FND08-D03-04 (iii), with coproducts and generators sized in universe w. -/
abbrev GiraudIntrinsic.{w,v,u} (E : Type u) [Category.{v} E] : Prop :=
  Specs.JointFoundations.FND08.GiraudIntrinsic.{w,v,u} E

end JointFoundations.FND08
