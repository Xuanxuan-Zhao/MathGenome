import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory

universe u v

namespace Specs.SchemeFoundations.FiniteMorphisms

/-- The coordinate algebra over each affine open is finite for the induced algebra structure. -/
def isFinite_iff_affine_and_moduleFinite : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y),
    IsFinite f ↔ IsAffineHom f ∧ ∀ (U : Y.Opens), IsAffineOpen U →
      letI := (f.app U).hom.toAlgebra
      Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U)

/-- On an affine open cover, check just the preimage affineness and module finiteness on its members. -/
def isFinite_iff_affineCover : Prop :=
  ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type v} (U : ι → Y.Opens),
    (∀ i, IsAffineOpen (U i)) → iSup U = ⊤ →
    (IsFinite f ↔ ∀ i, IsAffineOpen (f ⁻¹ᵁ U i) ∧
      letI := (f.app (U i)).hom.toAlgebra
      Module.Finite Γ(Y, U i) Γ(X, f ⁻¹ᵁ U i))

def isFinite_comp : Prop :=
  ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z),
    IsFinite f → IsFinite g → IsFinite (f ≫ g)

def isFinite_baseChange : Prop :=
  ∀ {X Y Y' X' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {p : X' ⟶ X} {f' : X' ⟶ Y'},
    IsPullback p f' f g → IsFinite f → IsFinite f'

end Specs.SchemeFoundations.FiniteMorphisms
