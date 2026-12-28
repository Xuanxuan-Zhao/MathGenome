import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Quillen
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ProjectiveModel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C05_03

open CategoryTheory HomotopicalAlgebra DerivedFormalization DerivedFormalization.Model

namespace Specs.JointFoundations.FND08.D03_02

universe w v₁ v₂ u₁ u₂ u

/-- The general clause uses the full D03-01 axioms and derived Hom comparison. -/
def derivedQuillen : Prop := Quillen.quillen.{w,v₁,v₂,u₁,u₂}

attribute [local instance] HasDerivedCategory.standard

/-- The localization comparison is for the very model with these three classes. -/
def projectiveDerived : Prop :=
  ∀ (S : Type u) [Ring S],
    let C := CochainComplex (ModuleCat.{u} S) ℤ
    let W : MorphismProperty C := fun _ _ f => IsQuasiIsomorphism f
    let P : MorphismProperty C := fun _ _ f => ∀ n : ℤ, Function.Surjective (f.f n)
    let L := (P ⊓ W).llp
    Models.Axioms.{u,u,u+1} C W L P ∧
    ∃ m : FunctorialModelCategory C,
      letI := m
      weakEquivalences C = W ∧ fibrations C = P ∧ cofibrations C = L ∧
      (∀ X : C, IsFibrant X) ∧
      (DerivedCategory.Q (C := ModuleCat.{u} S)).IsLocalization W ∧
      ∃ r : Replacement C,
        ∃ e : BifibrantObject.HoCat C ≌ DerivedCategory (ModuleCat.{u} S),
          Nonempty (r.localization ⋙ e.functor ≅ DerivedCategory.Q)

end Specs.JointFoundations.FND08.D03_02
