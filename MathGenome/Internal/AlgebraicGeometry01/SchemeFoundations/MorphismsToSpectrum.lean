import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MorphismsToSpectrum
import Mathlib.AlgebraicGeometry.Limits

/-! S08: morphisms to spectra and the affine anti-equivalence. -/

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace SchemeFoundations.MorphismsToSpectrum

open Specs.SchemeFoundations.AffineStructureSheaf (globalSectionsIso)

noncomputable def locallyRingedHomEquiv (X : LocallyRingedSpace.{u}) (A : CommRingCat.{u}) :
    (X ⟶ Spec.locallyRingedSpaceObj A) ≃ (A ⟶ LocallyRingedSpace.Γ.obj (op X)) :=
  (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op A)).symm.trans
    (opEquiv _ _)

noncomputable def schemeHomEquiv (X : Scheme.{u}) (A : CommRingCat.{u}) :
    (X ⟶ Spec A) ≃ (A ⟶ Scheme.Γ.obj (op X)) :=
  (ΓSpec.adjunction.homEquiv X (op A)).symm.trans (opEquiv _ _)

theorem locally_ringed_hom_equiv_apply (X : LocallyRingedSpace.{u}) (A : CommRingCat.{u})
    (f : X ⟶ Spec.locallyRingedSpaceObj A) :
    locallyRingedHomEquiv X A f =
      (globalSectionsIso A).hom ≫ LocallyRingedSpace.Γ.map f.op :=
  congrArg (fun h => h.unop)
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_counit (Y := op A) (g := f))

theorem locally_ringed_hom_equiv_natural_source {X Y : LocallyRingedSpace.{u}}
    {A : CommRingCat.{u}} (g : X ⟶ Y) (f : Y ⟶ Spec.locallyRingedSpaceObj A) :
    locallyRingedHomEquiv X A (g ≫ f) =
      locallyRingedHomEquiv Y A f ≫ LocallyRingedSpace.Γ.map g.op :=
  congrArg (fun h => h.unop)
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left_symm (Y := op A) g f)

theorem locally_ringed_hom_equiv_natural_ring (X : LocallyRingedSpace.{u})
    {A B : CommRingCat.{u}} (φ : A ⟶ B) (f : X ⟶ Spec.locallyRingedSpaceObj B) :
    locallyRingedHomEquiv X A (f ≫ Spec.locallyRingedSpaceMap φ) =
      φ ≫ locallyRingedHomEquiv X B f :=
  congrArg (fun h => h.unop)
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm f φ.op)

theorem scheme_hom_equiv_agrees (X : Scheme.{u}) (A : CommRingCat.{u}) (f : X ⟶ Spec A) :
    schemeHomEquiv X A f = locallyRingedHomEquiv X.toLocallyRingedSpace A f.toLRSHom :=
  rfl

theorem scheme_hom_equiv_apply (X : Scheme.{u}) (A : CommRingCat.{u}) (f : X ⟶ Spec A) :
    schemeHomEquiv X A f = (globalSectionsIso A).hom ≫ f.appTop :=
  (scheme_hom_equiv_agrees X A f).trans
    (locally_ringed_hom_equiv_apply X.toLocallyRingedSpace A f.toLRSHom)

theorem scheme_hom_equiv_symm_on_spectra {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    (schemeHomEquiv (Spec B) A).symm (φ ≫ (globalSectionsIso B).hom) = Spec.map φ := by
  apply (schemeHomEquiv (Spec B) A).symm_apply_eq.mpr
  exact (Scheme.ΓSpecIso_inv_naturality φ).trans (scheme_hom_equiv_apply _ _ _).symm

/-- The counit is an isomorphism and the affine schemes are the essential image
of the spectrum functor, giving this restriction of the adjunction. -/
noncomputable def affineEquivalence : AffineScheme.{u} ≌ CommRingCat.{u}ᵒᵖ :=
  AffineScheme.equivCommRingCat

theorem affine_equivalence_functors :
    affineEquivalence.{u}.functor = AffineScheme.Γ.rightOp ∧
      affineEquivalence.{u}.inverse = AffineScheme.Spec :=
  ⟨rfl, rfl⟩

theorem empty_scheme_iso_spec_zero :
    Nonempty ((∅ : Scheme.{u}) ≅ Spec (CommRingCat.of PUnit.{u + 1})) :=
  ⟨emptyIsInitial.uniqueUpToIso specPUnitIsInitial⟩

end SchemeFoundations.MorphismsToSpectrum
