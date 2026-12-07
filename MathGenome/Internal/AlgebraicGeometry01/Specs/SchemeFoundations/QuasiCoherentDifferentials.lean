import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Etale.Kaehler

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open CommRingCat.KaehlerDifferential (d)

universe u

namespace Specs.SchemeFoundations.QuasiCoherentDifferentials

noncomputable section

variable {X S : Scheme.{u}}

def quasicoherent : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), (relativeDifferentials f).IsQuasicoherent

/-- Normalization of the affine comparison on the universal differential. -/
def AffineSectionsComparison (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (h : U ≤ f ⁻¹ᵁ V)
    (e : CommRingCat.KaehlerDifferential (f.appLE V U h) ≅
      PresheafOfModulesOfCommRing.obj (R := X.presheaf) (relativeDifferentials f).val (op U)) : Prop :=
  ∀ b : Γ(X, U), e.hom (d (f := f.appLE V U h) b) = (relativeDifferential f).d b

def affine_sections : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (_ : IsAffineOpen U) (_ : IsAffineOpen V) (h : U ≤ f ⁻¹ᵁ V),
    ∃ e, AffineSectionsComparison f U V h e

/-- The sheaf comparison is normalized on the restrictions of the universal
differentials of sections on the affine source chart. -/
def affine_restriction : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (hU : IsAffineOpen U) (_ : IsAffineOpen V) (h : U ≤ f ⁻¹ᵁ V),
    let K := CommRingCat.KaehlerDifferential (f.appLE V U h)
    let M := relativeDifferentials f
    ∃ e : tilde K ≅ M.restrict hU.fromSpec,
      ∀ (W : (Spec Γ(X, U)).Opens) (b : Γ(X, U)),
        (M.restrictAppIso hU.fromSpec W).hom
          ((e.hom.app W) (tilde.toOpen K W (d b))) =
        (relativeDifferential f).d (X.presheaf.map
          (homOfLE (hU.fromSpec.image_le_opensRange W |>.trans hU.opensRange_fromSpec.le)).op b)

lemma appLE_square (f : X ⟶ S) {U U' : X.Opens} {V V' : S.Opens}
    (i : U' ≤ U) (j : V' ≤ V) (h : U ≤ f ⁻¹ᵁ V) (h' : U' ≤ f ⁻¹ᵁ V') :
    S.presheaf.map (homOfLE j).op ≫ f.appLE V' U' h' =
      f.appLE V U h ≫ X.presheaf.map (homOfLE i).op := by
  simp

/-- The normalized section comparisons commute with the functorial maps
of Kähler differentials for restrictions in either variable. -/
def affine_restriction_compatibility : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) {U U' : X.Opens} {V V' : S.Opens}
    (i : U' ≤ U) (j : V' ≤ V) (h : U ≤ f ⁻¹ᵁ V) (h' : U' ≤ f ⁻¹ᵁ V')
    (e : CommRingCat.KaehlerDifferential (f.appLE V U h) ≅
      PresheafOfModulesOfCommRing.obj (R := X.presheaf) (relativeDifferentials f).val (op U))
    (e' : CommRingCat.KaehlerDifferential (f.appLE V' U' h') ≅
      PresheafOfModulesOfCommRing.obj (R := X.presheaf) (relativeDifferentials f).val (op U')),
    AffineSectionsComparison f U V h e → AffineSectionsComparison f U' V' h' e' →
    ∀ m, e'.hom (CommRingCat.KaehlerDifferential.map (appLE_square f i j h h') m) =
      (relativeDifferentials f).val.map (homOfLE i).op (e.hom m)

/-- For the induced map on stalks, the comparison respects the scalar
action and the universal derivation, evaluated on representatives of germs. -/
def stalk_differentials : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (x : X),
    let M := relativeDifferentials f
    let K := CommRingCat.KaehlerDifferential (f.stalkMap x)
    ∃ e : M.presheaf.stalk x ≃+ K,
      (∀ (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) (m : PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)),
        e (M.presheaf.germ U x hx (r • m)) =
          X.presheaf.germ U x hx r • e (M.presheaf.germ U x hx m)) ∧
      (∀ (U : X.Opens) (hx : x ∈ U) (b : Γ(X, U)),
        e (M.presheaf.germ U x hx ((relativeDifferential f).d b)) =
          d (f := f.stalkMap x) (X.presheaf.germ U x hx b))

/-- Localizing both rings of a commutative square gives the corresponding
localized differential module by the map induced by the square. -/
def localization_differentials : Prop :=
  ∀ {A B A' B' : CommRingCat.{u}} {f : A ⟶ B} {f' : A' ⟶ B'}
    {g : A ⟶ A'} {g' : B ⟶ B'} (h : g ≫ f' = f ≫ g')
    (P : Submonoid A) (T : Submonoid B),
    letI := g.hom.toAlgebra
    letI := g'.hom.toAlgebra
    IsLocalization P A' → IsLocalization T B' →
    IsLocalizedModule T (CommRingCat.KaehlerDifferential.map h).hom

end

end Specs.SchemeFoundations.QuasiCoherentDifferentials
