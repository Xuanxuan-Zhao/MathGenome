import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u v

namespace Specs.SchemeFoundations.ClosedSubschemes

noncomputable section

/-- The ring quotient viewed as a morphism of affine schemes. -/
abbrev quotientImmersion (R : CommRingCat.{u}) (I : Ideal R) :
    Spec (CommRingCat.of (R ⧸ I)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- The associated ideal sheaf of an ideal of the defining ring of a spectrum. -/
def affineIdeal (R : CommRingCat.{u}) (I : Ideal R) : (Spec R).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)

/-- An ideal sheaf on the affine basis determines its sections on each open
by the affine restrictions of the ambient section. -/
def idealSections {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ (V : X.affineOpens) (h : V.1 ≤ U),
    (I.ideal V).comap (X.presheaf.map (homOfLE h).op).hom

/-- The ideal of germs obtained from the ideals on affine neighborhoods. -/
def idealStalk {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : { U : X.affineOpens // x ∈ U.1 }),
    (I.ideal U.1).map (X.presheaf.germ U.1.1 x U.2).hom

abbrev pushedStructure {Z X : Scheme.{u}} (f : Z ⟶ X) :=
  (TopCat.Sheaf.pushforward CommRingCat f.base).obj Z.sheaf

abbrev structureMap {Z X : Scheme.{u}} (f : Z ⟶ X) : X.sheaf ⟶ pushedStructure f :=
  ⟨f.c⟩

/-- The quotient of the structure sheaf, expressed by its universal property
with the prescribed ideal as the kernel on every open. -/
def IsSheafQuotient {X : Scheme.{u}} (I : X.IdealSheafData)
    {F : TopCat.Sheaf CommRingCat.{u} X}
    (q : X.sheaf ⟶ F) : Prop :=
  (∀ U : X.Opens, RingHom.ker (q.hom.app (op U)).hom = idealSections I U) ∧
  ∀ (G : TopCat.Sheaf CommRingCat.{u} X) (g : X.sheaf ⟶ G),
    (∀ U : X.affineOpens, I.ideal U ≤ RingHom.ker (g.hom.app (op U.1)).hom) →
    ∃! h : F ⟶ G, q ≫ h = g

/-- A quotient chart is an isomorphism over the given affine open. -/
def HasQuotientChart {Z X : Scheme.{u}} (f : Z ⟶ X) (U : X.affineOpens)
    (I : Ideal Γ(X, U)) : Prop :=
  ∃ e : (f ⁻¹ᵁ U.1).toScheme ≅ Spec (CommRingCat.of (Γ(X, U) ⧸ I)),
    f ∣_ U.1 = e.hom ≫ quotientImmersion Γ(X, U) I ≫ U.2.isoSpec.inv

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
def closedSubschemeEquivalenceType :=
  ∀ X : Scheme.{u}, (MorphismProperty.Over @IsClosedImmersion ⊤ X)ᵒᵖ ≌ X.IdealSheafData

/-- Taking the kernel and forming the closed subscheme of an ideal sheaf
are inverse up to compatible isomorphism over the ambient scheme. -/
def closedSubschemeEquivalence : closedSubschemeEquivalenceType.{u} :=
  IsClosedImmersion.overEquivIdealSheafData

def affine_quotient : Prop :=
  ∀ (R : CommRingCat.{u}) (I : Ideal R),
    IsClosedImmersion (quotientImmersion R I) ∧
    Set.range (quotientImmersion R I) = PrimeSpectrum.zeroLocus (I : Set R) ∧
    (quotientImmersion R I).ker = affineIdeal R I ∧
    IsSheafQuotient (affineIdeal R I) (structureMap (quotientImmersion R I))

def subscheme_affine_description : Prop :=
  ∀ {Z X : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f] (U : X.affineOpens),
    HasQuotientChart f U (f.ker.ideal U)

def ideal_sections_on_affine : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens),
    idealSections I U.1 = I.ideal U

/-- On a principal open the ideal on the affine basis is the localized
module of ideal sections, with the canonical restriction on numerators. -/
def ideal_sections_on_basic_open : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) (s : Γ(X, U)),
    letI : Algebra Γ(X, U) Γ(X, X.affineBasicOpen s) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
    ∃ e : LocalizedModule (Submonoid.powers s) (I.ideal U) ≃ₗ[Γ(X, U)]
        (I.ideal (X.affineBasicOpen s)).restrictScalars Γ(X, U),
      ∀ a : I.ideal U,
        (e (LocalizedModule.mk a 1)).val =
          X.presheaf.map (homOfLE (X.basicOpen_le s)).op a.val

def structure_sheaf_quotient : Prop :=
  ∀ {Z X : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f],
    IsSheafQuotient f.ker (structureMap f)

def structure_stalk_quotient : Prop :=
  ∀ {Z X : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f] (x : X),
    ∃ e : CommRingCat.of ((X.presheaf.stalk x) ⧸ idealStalk f.ker x) ≅
        TopCat.Presheaf.stalk (pushedStructure f).obj x,
      CommRingCat.ofHom (Ideal.Quotient.mk (idealStalk f.ker x)) ≫ e.hom =
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map f.c

def closed_immersion_iff_affine_cover_quotient : Prop :=
  ∀ {Z X : Scheme.{u}} (f : Z ⟶ X) {ι : Type v} (U : ι → X.affineOpens)
    (_ : IsOpenCover (fun i => (U i).1)),
    IsClosedImmersion f ↔ ∀ i, ∃ I, HasQuotientChart f (U i) I

def closed_immersion_iff_exists_affine_cover_quotient : Prop :=
  ∀ {Z X : Scheme.{u}} (f : Z ⟶ X),
    IsClosedImmersion f ↔
      ∃ (ι : Type u) (U : ι → X.affineOpens) (_ : IsOpenCover (fun i => (U i).1)),
        ∀ i, ∃ I, HasQuotientChart f (U i) I

def closed_immersions_compose : Prop :=
  ∀ {Z Y X : Scheme.{u}} (f : Z ⟶ Y) (g : Y ⟶ X)
    [IsClosedImmersion f] [IsClosedImmersion g], IsClosedImmersion (f ≫ g)

end

end Specs.SchemeFoundations.ClosedSubschemes
