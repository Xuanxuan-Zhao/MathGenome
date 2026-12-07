import Mathlib.AlgebraicGeometry.AffineScheme
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineStructureSheaf

/-! S08: the spectrum adjunction and its restriction to affine schemes. -/

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Specs.SchemeFoundations.MorphismsToSpectrum

def locallyRingedHomEquivType :=
  ∀ (X : LocallyRingedSpace.{u}) (A : CommRingCat.{u}),
    (X ⟶ Spec.locallyRingedSpaceObj A) ≃ (A ⟶ LocallyRingedSpace.Γ.obj (op X))

noncomputable def locallyRingedHomEquiv : locallyRingedHomEquivType :=
  fun X A => (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op A)).symm.trans
    (opEquiv _ _)

def schemeHomEquivType :=
  ∀ (X : Scheme.{u}) (A : CommRingCat.{u}),
    (X ⟶ Spec A) ≃ (A ⟶ Scheme.Γ.obj (op X))

noncomputable def schemeHomEquiv : schemeHomEquivType :=
  fun X A => (ΓSpec.adjunction.homEquiv X (op A)).symm.trans (opEquiv _ _)

/-- Pull back global sections after identifying the sections on the spectrum with A. -/
def locally_ringed_hom_equiv_apply : Prop :=
  ∀ (X : LocallyRingedSpace.{u}) (A : CommRingCat.{u})
    (f : X ⟶ Spec.locallyRingedSpaceObj A),
    locallyRingedHomEquiv X A f =
      (AffineStructureSheaf.globalSectionsIso A).hom ≫ LocallyRingedSpace.Γ.map f.op

def locally_ringed_hom_equiv_natural_source : Prop :=
  ∀ {X Y : LocallyRingedSpace.{u}} {A : CommRingCat.{u}}
    (g : X ⟶ Y) (f : Y ⟶ Spec.locallyRingedSpaceObj A),
    locallyRingedHomEquiv X A (g ≫ f) =
      locallyRingedHomEquiv Y A f ≫ LocallyRingedSpace.Γ.map g.op

def locally_ringed_hom_equiv_natural_ring : Prop :=
  ∀ (X : LocallyRingedSpace.{u}) {A B : CommRingCat.{u}}
    (u : A ⟶ B) (f : X ⟶ Spec.locallyRingedSpaceObj B),
    locallyRingedHomEquiv X A (f ≫ Spec.locallyRingedSpaceMap u) =
      u ≫ locallyRingedHomEquiv X B f

/-- The scheme correspondence agrees with the locally ringed space correspondence. -/
def scheme_hom_equiv_agrees : Prop :=
  ∀ (X : Scheme.{u}) (A : CommRingCat.{u}) (f : X ⟶ Spec A),
    schemeHomEquiv X A f = locallyRingedHomEquiv X.toLocallyRingedSpace A f.toLRSHom

def scheme_hom_equiv_apply : Prop :=
  ∀ (X : Scheme.{u}) (A : CommRingCat.{u}) (f : X ⟶ Spec A),
    schemeHomEquiv X A f = (AffineStructureSheaf.globalSectionsIso A).hom ≫ f.appTop

/-- For an affine source, the inverse correspondence is the spectrum functor
under the canonical global-sections identification. -/
def scheme_hom_equiv_symm_on_spectra : Prop :=
  ∀ {A B : CommRingCat.{u}} (u : A ⟶ B),
    (schemeHomEquiv (Spec B) A).symm (u ≫ (AffineStructureSheaf.globalSectionsIso B).hom) =
      Spec.map u

def affineEquivalenceType := AffineScheme.{u} ≌ CommRingCat.{u}ᵒᵖ

noncomputable def affineEquivalence : affineEquivalenceType :=
  AffineScheme.equivCommRingCat

/-- Affine schemes and commutative rings are related by the indicated canonical functors. -/
def affine_equivalence_functors : Prop :=
  affineEquivalence.{u}.functor = AffineScheme.Γ.rightOp ∧
    affineEquivalence.{u}.inverse = AffineScheme.Spec

/-- The one-element ring represents the empty scheme. -/
def empty_scheme_iso_spec_zero : Prop :=
  Nonempty ((∅ : Scheme.{u}) ≅ Spec (CommRingCat.of PUnit.{u + 1}))

end Specs.SchemeFoundations.MorphismsToSpectrum
