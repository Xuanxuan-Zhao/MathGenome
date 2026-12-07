import Mathlib.AlgebraicGeometry.Restrict

/-! G02: open immersions and the universal property of an open subscheme. -/

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.OpenImmersionFactorization

/-- The canonical inclusion of the open subscheme equipped with the restricted sheaf. -/
def inclusion_is_open_immersion : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens), IsOpenImmersion U.ι

/-- An open immersion identifies its source with its open image, uniquely over the target. -/
def unique_iso_to_open_image : Prop :=
  ∀ (Z X : Scheme.{u}) (i : Z ⟶ X) [IsOpenImmersion i],
    ∃! e : Z ≅ i.opensRange.toScheme, e.hom ≫ i.opensRange.ι = i

def factorization_iff : Prop :=
  ∀ (Y X : Scheme.{u}) (h : Y ⟶ X) (U : X.Opens),
    (∃ k : Y ⟶ U.toScheme, k ≫ U.ι = h) ↔ Set.range h ⊆ (U : Set X)

def factorization_unique : Prop :=
  ∀ (Y X : Scheme.{u}) (h : Y ⟶ X) (U : X.Opens),
    Set.range h ⊆ (U : Set X) → ∃! k : Y ⟶ U.toScheme, k ≫ U.ι = h

def composition_is_open_immersion : Prop :=
  ∀ (Z Y X : Scheme.{u}) (i : Z ⟶ Y) (j : Y ⟶ X),
    IsOpenImmersion i → IsOpenImmersion j → IsOpenImmersion (i ≫ j)

end Specs.SchemeFoundations.OpenImmersionFactorization
