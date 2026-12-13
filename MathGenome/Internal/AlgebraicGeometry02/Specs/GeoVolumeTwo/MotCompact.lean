import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYoneda
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered

open CategoryTheory MonoidalCategory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.CompactGeneration
open Yoneda
variable {B C D : SSet.{u+1}}

/-- Finite diagrams of generators, including the empty diagram. -/
def FiniteColimitOf (j : B ⟶ C) (x : Vertex C) : Prop :=
  ∃ K : SSet.{u+1}, Filtered.Below Cardinal.aleph0.{u} K ∧
    ∃ f : K ⟶ C, (∀ k : Vertex K, ∃ b : Vertex B, f.app _ k = j.app _ b) ∧
      ∃ c, IsColimit f c ∧ apex f c = x

def Presentation (G : Set (Vertex C)) (y : Vertex C) : Prop :=
  ∃ J : SSet.{u+1}, Small.{u} J.N ∧ FilteredAt Cardinal.aleph0.{u} J ∧
    ∃ f : J ⟶ C, (∀ k : Vertex J, f.app _ k ∈ G) ∧
      ∃ c, IsColimit f c ∧ apex f c = y

def RetractsFrom (x y : Vertex C) : Prop :=
  ∃ (i : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y)
    (r : SSet.HomotopyCategory.mk y ⟶ SSet.HomotopyCategory.mk x), i ≫ r = 𝟙 _

def Generated (C : SSet.{u+1}) (P : Vertex C → Prop) : Prop :=
  ∃ G : Set (Vertex C), Small.{u} G ∧
    (∀ x ∈ G, ∀ y ∈ G, SmallMapping.{u+1,u} x y) ∧
    (∀ x ∈ G, P x) ∧ (∀ y, Presentation G y)

def Conclusion (C : SSet.{u+1}) (P : Vertex C → Prop) : Prop :=
  Presentable.{u+1,u} C ∧ Generated C P ∧
  (∀ x, P x → Compact.{u+1,u} x) ∧
  ∀ x, Compact.{u+1,u} x → ∃ y, P y ∧ RetractsFrom x y

/-- Precomposition by a specified arrow is an equivalence on mapping spaces.
The family of triangles specifies the composite. -/
def Orthogonal (a b z : Vertex C) (s : Vertex (Mapping Δ[1] C)) : Prop :=
  ∃ (e : mappingSpace b z ⟶ mappingSpace a z)
    (h : mappingSpace b z ⟶ Mapping Δ[2] C),
    WeakEquivalence e ∧ h ≫ edgeRestriction _ 2 = SSet.const s ∧
    h ≫ edgeRestriction _ 0 = forgetEndpoints _ _ ∧
    h ≫ edgeRestriction _ 1 = e ≫ forgetEndpoints _ _

def Local {I : Type u} (s : I → Vertex (Mapping Δ[1] C)) (z : Vertex C) : Prop :=
  ∀ i, Orthogonal ((evalAt C 1 0).app _ (s i)) ((evalAt C 1 1).app _ (s i)) z (s i)

/-- Fully faithful inclusion of the local objects and a universal unit. -/
def Reflects {I : Type u} (s : I → Vertex (Mapping Δ[1] C)) (L : C ⟶ D) (R : D ⟶ C) : Prop :=
  fullyFaithful R ∧
  (∀ z, Local s z ↔ ∃ y : Vertex D, Nonempty
    (SSet.HomotopyCategory.mk z ≅ SSet.HomotopyCategory.mk (R.app _ y))) ∧
  ∃ η : C ⟶ Mapping Δ[1] C, η ≫ evalAt _ 1 0 = 𝟙 _ ∧ η ≫ evalAt _ 1 1 = L ≫ R ∧
    ∀ x : Vertex C, ∀ y : Vertex D, Orthogonal x ((L ≫ R).app _ x) (R.app _ y) (η.app _ x)

def Image (P : Vertex C → Prop) (L : C ⟶ D) (y : Vertex D) : Prop :=
  ∃ x, P x ∧ L.app _ x = y

def PreservesFiltered (R : D ⟶ C) : Prop :=
  ∀ J : SSet.{u+1}, Small.{u} J.N → FilteredAt Cardinal.aleph0.{u} J →
    ∀ (f : J ⟶ D) c, IsColimit f c →
      ∃ d, Diagram.imageCocone R f c d ∧ IsColimit _ d

namespace Expected

def presheaf : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∃ j : B ⟶ presheaves B, represents j ∧ fullyFaithful j ∧ dense.{u,u+1} j ∧
      (∀ b : Vertex B, Compact.{u+1,u} (j.app _ b)) ∧
      Conclusion (presheaves B) (FiniteColimitOf j)

def localization : Prop :=
  ∀ (C D : SSet.{u+1}) [C.Quasicategory] [D.Quasicategory]
    (P : Vertex C → Prop), Conclusion C P →
    ∀ (I : Type u) (s : I → Vertex (Mapping Δ[1] C)),
      (∀ i (k : Fin 2), Compact.{u+1,u} ((evalAt C 1 k).app _ (s i))) →
      ∀ (L : C ⟶ D) (R : D ⟶ C), Reflects s L R →
        PreservesFiltered R ∧ Conclusion D (Image P L) ∧
        ∀ x : Vertex C, Compact.{u+1,u} x → Compact.{u+1,u} (L.app _ x)

end Expected
end GeoVolumeTwo.Mot.CompactGeneration
