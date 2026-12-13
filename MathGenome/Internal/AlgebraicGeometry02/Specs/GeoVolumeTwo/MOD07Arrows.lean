import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD07Diagram

open AlgebraicGeometry CategoryTheory
universe u
noncomputable section
namespace GeoVolumeTwo.MOD07Descent
open Deformations

variable {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
  {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
  {e : SmallExtension A B} {C : CoverDiagram D I}

/-- Chart isomorphisms over the extended base fixing the given old charts. -/
abbrev LocalIso (P Q : LocalDiagram e C) :=
  {p : P.Y ≅ Q.Y // (∀ i, p.hom.app i ≫ Q.a.app i = P.a.app i) ∧
    ∀ i, P.r.app i ≫ p.hom.app i = Q.r.app i}

end GeoVolumeTwo.MOD07Descent

namespace Specs.GeoVolumeTwo.MOD07Arrows
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Deformations _root_.GeoVolumeTwo.MOD07Descent

def arrows : Prop :=
  ∀ {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
    {e : SmallExtension A B} {C : CoverDiagram D I},
    ∃ E : ∀ (P Q : LocalDiagram e C) (L M : Lift e D),
        Realization P L → Realization Q M → ((L ⟶ M) ≃ LocalIso P Q),
      (∀ P Q L M (u : Realization P L) (v : Realization Q M) (f : L ⟶ M) i,
        u.u.app i ≫ f.val.hom.left = (E P Q L M u v f).val.hom.app i ≫ v.u.app i) ∧
      ∀ P Q R L M N (u : Realization P L) (v : Realization Q M) (w : Realization R N)
        (f : L ⟶ M) (g : M ⟶ N),
        (E P R L N u w (f ≫ g)).val = (E P Q L M u v f).val ≪≫ (E Q R M N v w g).val

end Specs.GeoVolumeTwo.MOD07Arrows
