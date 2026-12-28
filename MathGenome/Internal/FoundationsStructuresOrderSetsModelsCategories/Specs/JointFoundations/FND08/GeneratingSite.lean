import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EffectiveEpis
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.InducedCategory

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08
universe w u

def EpicCover {E : Type u} [Category.{w} E] [HasCoproducts.{w} E]
    {X : E} (S : Sieve X) : Prop :=
  ∃ (I : Type w) (D : I → E) (f : ∀ i, D i ⟶ X),
    (∀ i, S (f i)) ∧ Epi (Sigma.desc f)

/-- The small site uses the indices as objects, retaining all maps between generators. -/
def GeneratingSite : Prop :=
  ∀ (E : Type u) [Category.{w} E] (H : GiraudIntrinsic.{w} E),
    letI := H.2.1
    ∃ J : GrothendieckTopology E,
      (∀ (X : E) (S : Sieve X), S ∈ J X ↔ EpicCover S) ∧ J.Subcanonical ∧
      ∀ (I : Type w) (G : I → E),
        (∀ (X Y : E) (f g : X ⟶ Y), (∀ i (h : G i ⟶ X), h ≫ f = h ≫ g) → f = g) →
        (inducedFunctor G).IsCoverDense J ∧
        ∀ (X : InducedCategory E G) (S : Sieve X),
          S ∈ (inducedFunctor G).inducedTopology J X ↔
            S.functorPushforward (inducedFunctor G) ∈ J ((inducedFunctor G).obj X)

end Specs.JointFoundations.FND08
