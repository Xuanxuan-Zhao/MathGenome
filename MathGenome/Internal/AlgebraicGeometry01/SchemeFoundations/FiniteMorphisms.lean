import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory

universe u v

namespace SchemeFoundations.FiniteMorphisms

/-- A finite morphism is affine with module-finite coordinate algebras over affine opens. -/
theorem isFinite_iff_affine_and_moduleFinite {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsFinite f ↔ IsAffineHom f ∧ ∀ (U : Y.Opens), IsAffineOpen U →
      letI := (f.app U).hom.toAlgebra
      Module.Finite Γ(Y, U) Γ(X, f ⁻¹ᵁ U) :=
  isFinite_iff f

set_option backward.isDefEq.respectTransparency.types false in
/-- Finiteness can be checked on any affine open cover of the target. -/
theorem isFinite_iff_affineCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type v} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcover : iSup U = ⊤) :
    IsFinite f ↔ ∀ i, IsAffineOpen (f ⁻¹ᵁ U i) ∧
      letI := (f.app (U i)).hom.toAlgebra
      Module.Finite Γ(Y, U i) Γ(X, f ⁻¹ᵁ U i) := by
  constructor
  · intro hf i
    obtain ⟨hAffine, hFinite⟩ := (isFinite_iff_affine_and_moduleFinite f).mp hf
    exact ⟨hAffine.isAffine_preimage (U i) (hU i), hFinite (U i) (hU i)⟩
  · intro h
    refine HasAffineProperty.of_iSup_eq_top (P := @IsFinite) (f := f)
      (fun i ↦ ⟨U i, hU i⟩) hcover ?_
    intro i
    have hFinite : (f.app (U i)).hom.Finite := (h i).2
    refine ⟨(h i).1, ?_⟩
    change (f ∣_ U i).appTop.hom.Finite
    rw [morphismRestrict_appTop]
    let comparison := X.presheaf.map (eqToHom (image_morphismRestrict_preimage f (U i) ⊤)).op
    change (f.app ((U i).ι ''ᵁ ⊤) ≫ comparison).hom.Finite
    have : IsIso comparison := inferInstance
    rw [CommRingCat.hom_comp, RingHom.finite_respectsIso.cancel_right_isIso]
    rwa [Scheme.Opens.ι_image_top]

/-- Finite scheme morphisms compose. -/
theorem isFinite_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsFinite f) (hg : IsFinite g) : IsFinite (f ≫ g) :=
  MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsFinite) f g hf hg

/-- The base change of a finite morphism along any scheme morphism is finite. -/
theorem isFinite_baseChange {X Y Y' X' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {p : X' ⟶ X} {f' : X' ⟶ Y'} (sq : IsPullback p f' f g) (hf : IsFinite f) :
    IsFinite f' :=
  MorphismProperty.of_isPullback (P := @IsFinite) sq hf

end SchemeFoundations.FiniteMorphisms
