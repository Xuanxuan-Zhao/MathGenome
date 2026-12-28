import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.DenseRestriction
import Mathlib.Topology.Sheaves.SheafCondition.Sites

open CategoryTheory TopologicalSpace
namespace Specs.JointFoundations.FND08

universe w uB vB uC vC

/-- Restriction is an equivalence. Only hom sets with source in the
subcategory need to be small in the universe of sections. -/
def denseComparison : Prop :=
  ∀ {B : Type uB} [Category.{vB} B] {C : Type uC} [Category.{vC} C]
    (i : B ⥤ C) [i.Full] [i.Faithful] (J : GrothendieckTopology C)
    [i.IsCoverDense J] [Small.{w} B] [∀ (b : B) (U : C), Small.{w} (i.obj b ⟶ U)],
    (i.sheafPushforwardContinuous (Type w) (i.inducedTopology J) J).IsEquivalence

/-- An indexed basis with the full category structure inherited from opens.
A covering sieve on the basis covers the underlying open pointwise. -/
def basisComparison : Prop :=
  ∀ (X : TopCat.{uC}) {ι : Type uB} [Small.{w} ι] (b : ι → Opens X),
    Opens.IsBasis (Set.range b) →
    let i := inducedFunctor b
    let J := Opens.grothendieckTopology X
    ∃ h : i.IsCoverDense J, letI := h
      (i.sheafPushforwardContinuous (Type w) (i.inducedTopology J) J).IsEquivalence ∧
      ∀ (U : InducedCategory (Opens X) b) (S : Sieve U),
        Covers (i.inducedTopology J) S ↔
          ∀ x ∈ i.obj U, ∃ (V : InducedCategory (Opens X) b) (f : V ⟶ U), S f ∧ x ∈ i.obj V

end Specs.JointFoundations.FND08
