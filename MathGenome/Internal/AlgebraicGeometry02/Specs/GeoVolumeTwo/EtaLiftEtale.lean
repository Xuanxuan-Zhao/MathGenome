import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Limits
import Mathlib.AlgebraicGeometry.Sites.Etale

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open scoped TensorProduct
universe u

namespace Specs.GeoVolumeTwo.EtaLiftEtale

def affineLift : Prop :=
  ∀ (A : Type u) [CommRing A] (I : Ideal A)
    (B : Type u) [CommRing B] [Algebra (A ⧸ I) B] [Algebra.Etale (A ⧸ I) B],
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C),
      Algebra.Etale A C ∧ Nonempty (((A ⧸ I) ⊗[A] C) ≃ₐ[A ⧸ I] B)

-- The full étale subcategories of the slices, with their jointly surjective families.
def maps : Prop :=
  ∀ {Z S : Scheme.{u}} (i : Z ⟶ S) [IsClosedImmersion i] [Surjective i]
    (X Y : Over S) [Etale X.hom] [Etale Y.hom],
    Function.Bijective (fun f : X ⟶ Y => (baseChange i).map f)

def objects : Prop :=
  ∀ {Z S : Scheme.{u}} (i : Z ⟶ S) [IsClosedImmersion i] [Surjective i]
    (X : Over Z) [Etale X.hom], ∃ Y : Over S, Etale Y.hom ∧
      Nonempty ((baseChange i).obj Y ≅ X) ∧ (IsFinite X.hom → IsFinite Y.hom)

def covers : Prop :=
  ∀ {Z S : Scheme.{u}} (i : Z ⟶ S) [IsClosedImmersion i] [Surjective i]
    (Y : Over S) [Etale Y.hom] {J : Type u} (X : J → Over S)
    [∀ j, Etale (X j).hom] (f : ∀ j, X j ⟶ Y),
    (∀ y : Y.left, ∃ j, y ∈ Set.range (f j).left) ↔
    (∀ y : ((baseChange i).obj Y).left, ∃ j, y ∈ Set.range ((baseChange i).map (f j)).left)

end Specs.GeoVolumeTwo.EtaLiftEtale
