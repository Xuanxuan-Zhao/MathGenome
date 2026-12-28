import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RepresentableOverlaps
import Mathlib.CategoryTheory.Sites.Subsheaf

open CategoryTheory CategoryTheory.Limits Opposite
namespace Specs.JointFoundations.FND08
universe w u

def GeneratorLifts : Prop :=
  ∀ (E : Type u) [Category.{w} E] (H : GiraudIntrinsic.{w} E),
    letI := H.2.1
    ∀ (I : Type w) (G : I → E),
    (∀ (X Y : E) (f g : X ⟶ Y), (∀ i (h : G i ⟶ X), h ≫ f = h ≫ g) → f = g) →
    ∀ (F : Eᵒᵖ ⥤ Type w) (U : E) (x : F.obj (op U)),
      ∃ (K : Type w) (D : K → E) (f : ∀ k, D k ⟶ U),
        Epi (Sigma.desc f) ∧ ∀ k, ∃ (i : Σ j, F.obj (op (G j))) (a : D k ⟶ G i.1),
          F.map (f k).op x = F.map a.op i.2

def SubsheafRepresentation : Prop :=
  ∀ (E : Type u) [Category.{w} E] (H : GiraudIntrinsic.{w} E),
    letI := H.2.1
    ∀ (J : GrothendieckTopology E),
    (∀ (U : E) (S : Sieve U), S ∈ J U ↔ EpicCover S) →
    ∀ (F : Eᵒᵖ ⥤ Type w), Presheaf.IsSheaf J F →
    ∀ (X : E) (m : F ⟶ yoneda.obj X), (∀ T, Function.Injective (m.app T)) →
    ∃ Q : E, Nonempty (yoneda.obj Q ≅ F)

def SectionOverlap : Prop :=
  ∀ (E : Type u) [Category.{w} E] (H : GiraudIntrinsic.{w} E),
    letI := H.2.1
    ∀ (J : GrothendieckTopology E),
    (∀ (U : E) (S : Sieve U), S ∈ J U ↔ EpicCover S) →
    ∀ (F : Eᵒᵖ ⥤ Type w), Presheaf.IsSheaf J F →
    letI := H.1
    ∀ (A B : E) (s : F.obj (op A)) (t : F.obj (op B)),
      ∃ S : Subfunctor (yoneda.obj (A ⨯ B)), Presheaf.IsSheaf J S.toFunctor ∧
        ∀ (T : E) (p : T ⟶ A ⨯ B), p ∈ S.obj (op T) ↔
          F.map (p ≫ prod.fst).op s = F.map (p ≫ prod.snd).op t

def GeneratorRepresentation : Prop :=
  ∀ (E : Type u) [Category.{w} E] (H : GiraudIntrinsic.{w} E),
    letI := H.2.1
    ∀ (J : GrothendieckTopology E),
    (∀ (U : E) (S : Sieve U), S ∈ J U ↔ EpicCover S) →
    ∀ (F : Eᵒᵖ ⥤ Type w), Presheaf.IsSheaf J F →
    ∃ Q : E, Nonempty (yoneda.obj Q ≅ F)

end Specs.JointFoundations.FND08
