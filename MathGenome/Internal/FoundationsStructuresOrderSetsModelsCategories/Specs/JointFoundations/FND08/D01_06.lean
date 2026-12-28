import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentComposition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentLifts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CoherentDiscrete
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_05

open CategoryTheory SSet Opposite
open scoped Simplicial
namespace Specs.JointFoundations.FND08
universe u v

/-- Isomorphism in the component category, written using representatives
of both arrows and the two inverse equations in π₀. -/
def ComponentIso {B : Type v} [S : SimplicialCategory.{u} B] (a b : B) : Prop :=
  ∃ (x : (S.Hom a b) _⦋0⦌) (y : (S.Hom b a) _⦋0⦌),
    π₀.mk ((S.comp a b a).app _ (y,x)) = π₀.mk (PQ.unit a (op ⦋0⦌)) ∧
    π₀.mk ((S.comp b a b).app _ (x,y)) = π₀.mk (PQ.unit b (op ⦋0⦌))

def CoherentCriterion : Prop :=
  ∀ {A B : Type u} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
    (F : SimplicialFunctor A B), LocallyKan A → LocallyKan B →
    ∃ _qa : Quasicategory (CoherentNerve A), ∃ _qb : Quasicategory (CoherentNerve B),
    (CategoricalEquivalence (CoherentNerveMap F) ↔
      (∀ b : B, ∃ a : A, ComponentIso (F.obj a) b) ∧
      ∀ a b : A, WeakHomotopyEquivalence (F.map a b))

def D01_06 : Prop :=
  coherentQuasicategoryType.{u,v} ∧ coherentInnerType.{u,v} ∧ coherentTrivialType.{u,v} ∧
  Mapping.coherent.{u} ∧ CoherentComposition.result.{u} ∧ CoherentCriterion.{u} ∧
  HC.DiscreteComparison.{u,v}

def CoherentCriterionLarge : Prop :=
  ∀ {A B : Type v} [SimplicialCategory.{u} A] [SimplicialCategory.{u} B]
    (F : SimplicialFunctor A B), LocallyKan A → LocallyKan B →
    ∃ _qa : Quasicategory (CoherentNerve A), ∃ _qb : Quasicategory (CoherentNerve B),
    (CategoricalEquivalence (CoherentNerveMap F) ↔
      (∀ b : B, ∃ a : A, ComponentIso (F.obj a) b) ∧
      ∀ a b : A, WeakHomotopyEquivalence (F.map a b))

open CoherentComposition.Large in
def LargeMapping : Prop :=
  ∃ r : ∀ {A : Type v} [S : SimplicialCategory.{u} A] (a b : A),
      Upl.{u,v} (S.Hom a b) ⟶ PQ.R a b,
    (∀ {A : Type v} [S : SimplicialCategory.{u} A], LocallyKan A → ∀ a b : A,
      KanComplex (Upl.{u,v} (S.Hom a b)) ∧ Mapping.tests (r a b) ∧
      Mapping.tests (RightPinch (PQ.vertex a) (PQ.vertex b)) ∧
      Mapping.tests (r a b ≫ RightPinch _ _)) ∧
    (∀ {A B : Type v} [S : SimplicialCategory.{u} A] [_U : SimplicialCategory.{u} B]
      (F : SimplicialFunctor A B) (a b : A) (n : SimplexCategory)
      (x : (S.Hom a b).obj (op n)),
      ((r (F.obj a) (F.obj b)).app _ ⟨(F.map a b).app _ x⟩).val =
        ((r a b).app _ ⟨x⟩).val ≫ CoherentNerveMap F) ∧
    ∀ {A : Type v} [S : SimplicialCategory.{u} A] (a b : A)
      (t : Upl.{u,v} (S.Hom a b) ⟶ Wide.M a b),
      (∀ n (x : (S.Hom a b).obj (op n)), Wide.Matches (n := n) (t.app _ ⟨x⟩)
        (Wide.pinch.app n ≫ PQ.proj.app n ≫ yonedaEquiv.symm x)) →
      r a b ≫ RightPinch _ _ = t

def D01_06Large : Prop :=
  D01_06.{u,v} ∧ Mapping.representatives.{u,v} ∧
  LargeMapping.{u,v} ∧ CoherentComposition.Large.result.{u,v} ∧ CoherentCriterionLarge.{u,v}

end Specs.JointFoundations.FND08
