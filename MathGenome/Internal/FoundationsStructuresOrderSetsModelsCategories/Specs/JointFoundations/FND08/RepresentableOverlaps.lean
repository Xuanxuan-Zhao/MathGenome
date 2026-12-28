import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.GeneratingSite

open CategoryTheory CategoryTheory.Limits Opposite
namespace Specs.JointFoundations.FND08
universe w u

/-- By Yoneda the sections s are the maps from the representables.
The last hypothesis gives the universal elements of their pairwise
fiber products, including uniqueness on every test object. -/
def RepresentableOverlaps : Prop :=
  ∀ (E : Type u) [Category.{w} E] (H : GiraudIntrinsic.{w} E),
    letI := H.2.1
    ∀ (J : GrothendieckTopology E),
    (∀ (U : E) (S : Sieve U), S ∈ J U ↔ EpicCover S) →
    ∀ (F : Eᵒᵖ ⥤ Type w), Presheaf.IsSheaf J F →
    ∀ (I : Type w) (X : I → E) (s : ∀ i, F.obj (op (X i))),
    (∀ (U : E) (x : F.obj (op U)), ∃ (K : Type w) (D : K → E) (f : ∀ k, D k ⟶ U),
      Epi (Sigma.desc f) ∧ ∀ k, ∃ (i : I) (a : D k ⟶ X i), F.map (f k).op x = F.map a.op (s i)) →
    (∀ i j, ∃ (R : E) (l : R ⟶ X i) (r : R ⟶ X j),
      F.map l.op (s i) = F.map r.op (s j) ∧
      ∀ (T : E) (a : T ⟶ X i) (b : T ⟶ X j), F.map a.op (s i) = F.map b.op (s j) →
        ∃! k : T ⟶ R, k ≫ l = a ∧ k ≫ r = b) →
    ∃ Q : E, Nonempty (yoneda.obj Q ≅ F)

end Specs.JointFoundations.FND08
