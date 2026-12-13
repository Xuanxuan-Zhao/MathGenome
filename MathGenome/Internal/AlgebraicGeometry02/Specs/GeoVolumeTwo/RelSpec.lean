import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineMorphismCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.QuasiCoherentAffineTest Specs.SchemeFoundations.RelativeSpectrum
open SchemeFoundations.AffineMorphismCriterion
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.RelSpec
open _root_.GeoVolumeTwo
set_option backward.isDefEq.respectTransparency false

abbrev affine (S : Scheme.{u}) : ObjectProperty (Over S) := fun X => IsAffineHom X.hom
abbrev Aff (S : Scheme.{u}) := (affine S).FullSubcategory
abbrev qc (S : Scheme.{u}) : ObjectProperty (AlgebraSheaf S) := @IsQCAlgebra S

def direct (S : Scheme.{u}) : (Aff S)ᵒᵖ ⥤ QCAlgebra S :=
  (qc S).lift ((affine S).ι.op ⋙ testAlgebraFunctor S)
    (fun X => affine_pushforward_quasiCoherent X.unop.obj.hom X.unop.property)

def duality : Prop := ∀ S : Scheme.{u}, (direct S).IsEquivalence

def charts : Prop :=
  SchemeFoundations.RelativeSpectrum.relativeSpectrum_gluing.{u} ∧
  SchemeFoundations.AffineMorphismCriterion.relative_spectrum_affine.{u} ∧
  SchemeFoundations.AffineMorphismCriterion.affine_reconstruction.{u} ∧
  SchemeFoundations.RelativeSpectrum.relativeSpectrum_represents.{u}

def affinePull {S T : Scheme.{u}} (g : T ⟶ S) : Aff S ⥤ Aff T :=
  (affine T).lift ((affine S).ι ⋙ baseChange g) (fun X => by
    change IsAffineHom (pullback.snd X.obj.hom g)
    exact MorphismProperty.pullback_snd _ _ X.property)

/-- Extension of scalars via the duality. Its affine tensor formula is given below. -/
def extend {S T : Scheme.{u}} (g : T ⟶ S) [(direct S).IsEquivalence] :
    QCAlgebra S ⥤ QCAlgebra T :=
  (direct S).inv ⋙ (affinePull g).op ⋙ direct T

def comparison : Prop :=
  ∀ {S T : Scheme.{u}} (g : T ⟶ S) [_e : (direct S).IsEquivalence]
    [_e' : (direct T).IsEquivalence],
    Nonempty (extend g ⋙ (direct T).inv ≅ (direct S).inv ⋙ (affinePull g).op) ∧
    Nonempty (direct S ⋙ extend g ≅ (affinePull g).op ⋙ direct T) ∧
    ∀ B : QCAlgebra S, Nonempty (((direct S).inv.obj B).unop.obj ≅ relativeSpectrum S B)

/-- The tensor comparison on arbitrary affine charts, with both canonical maps.
The pushout in commutative rings is the tensor product. -/
def tensor : Prop :=
  ∀ {X Y S T : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) (_ : IsAffineHom f)
    {U : S.Opens} {V : T.Opens} (_ : IsAffineOpen U) (_ : IsAffineOpen V)
    (h : V ≤ g ⁻¹ᵁ U),
    IsPushout (f.app U) (g.appLE U V h)
      (p.appLE (f ⁻¹ᵁ U) (q ⁻¹ᵁ V) (by
        rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
        exact q.preimage_mono h)) (q.app V)

def finite : Prop :=
  ∀ (S : Scheme.{u}) (B : QCAlgebra S),
    IsFinite (relativeSpectrum S B).hom ↔ ∀ U : S.Opens, IsAffineOpen U →
      letI := (algebraSections B.obj U).hom.hom.toAlgebra
      Module.Finite Γ(S, U) (algebraSections B.obj U).right

/-- Finite locally free morphisms and their constant degree version are defined
by affineness and local frames of the direct image of the structure sheaf. -/
def locallyFree : Prop :=
  ∀ (S : Scheme.{u}) (B : QCAlgebra S),
    let P := relativeSpectrum S B
    let M := (underlyingModule S).obj (testAlgebra P)
    let N := (underlyingModule S).obj B.obj
    ((IsAffineHom P.hom ∧ IsFiniteLocallyFree M) ↔ IsFiniteLocallyFree N) ∧
    ∀ d : ℕ, (IsAffineHom P.hom ∧ IsLocallyFreeOfRank M d) ↔ IsLocallyFreeOfRank N d

end Specs.GeoVolumeTwo.RelSpec
