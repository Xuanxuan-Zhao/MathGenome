import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
noncomputable section

namespace GeoVolumeTwo.Hilb
variable {B S Y : Scheme.{u}}

/-- Finite locally free, in the finite, flat, locally finitely presented formulation. -/
def Degree (p : Y ⟶ S) (d : ℕ) : Prop :=
  IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ ∀ s, p.finrank s = d

/-- On an affine open chart the sections of the direct image algebra
are the global sections of the inverse image, with scalars via appTop.
Finite presentation and flatness are the module criterion for finite
local freeness, and the rank is checked at every prime. -/
def ChartRank {R A : CommRingCat.{u}} (φ : R ⟶ A) (d : ℕ) : Prop :=
  letI := φ.hom.toAlgebra
  Module.FinitePresentation R A ∧ Module.Flat R A ∧ ∀ x : PrimeSpectrum R,
    Module.rankAtStalk A x = d

def AffineDegree (p : Y ⟶ S) (d : ℕ) : Prop :=
  IsAffineHom p ∧ ∀ (U : Scheme.{u}) [IsAffine U] (j : U ⟶ S) [IsOpenImmersion j],
    ChartRank (pullback.snd p j).appTop d

variable (X : Over B) (d : ℕ)
abbrev space (T : Over B) := pullback X.hom T.hom
abbrev proj (T : Over B) : space X T ⟶ T.left := pullback.snd _ _

/-- Closed subschemes are encoded canonically by their quasi-coherent ideals. -/
def Family (T : Over B) :=
  {I : (space X T).IdealSheafData // Degree (I.subschemeι ≫ proj X T) d}

def Ideals (T : Over B) :=
  {I : (space X T).IdealSheafData // AffineDegree (I.subschemeι ≫ proj X T) d}

variable {T U V : Over B}
def change (f : U ⟶ T) : space X U ⟶ space X T :=
  pullback.lift (pullback.fst _ _) (proj X U ≫ f.left)
    (by rw [Category.assoc, Over.w]; exact pullback.condition)

def inverseIdeal (f : U ⟶ T) (I : (space X T).IdealSheafData) :
    (space X U).IdealSheafData :=
  (pullback.snd I.subschemeι (change X f)).ker

structure Laws : Prop where
  stable : ∀ {T U : Over B} (f : U ⟶ T) (I : Family X d T),
    Degree ((inverseIdeal X f I.val).subschemeι ≫ proj X U) d
  identity : ∀ (T : Over B) (I : (space X T).IdealSheafData),
    inverseIdeal X (𝟙 T) I = I
  composition : ∀ {T U V : Over B} (f : U ⟶ T) (g : V ⟶ U)
    (I : (space X T).IdealSheafData),
    inverseIdeal X (g ≫ f) I = inverseIdeal X g (inverseIdeal X f I)

def presheaf (h : Laws X d) : (Over B)ᵒᵖ ⥤ Type u where
  obj T := Family X d T.unop
  map f := TypeCat.ofHom fun I => ⟨inverseIdeal X f.unop I.val, h.stable f.unop I⟩
  map_id T := by apply ConcreteCategory.hom_ext; intro I; exact Subtype.ext (h.identity T.unop I.val)
  map_comp f g := by apply ConcreteCategory.hom_ext; intro I; exact Subtype.ext (h.composition f.unop g.unop I.val)

def universal (h : Laws X d) (H : Over B) (r : (presheaf X d h).RepresentableBy H) :
    Family X d H := r.homEquiv (𝟙 H)

end GeoVolumeTwo.Hilb

namespace Specs.GeoVolumeTwo.HilbFunctor
open _root_.GeoVolumeTwo.Hilb

def laws : Prop := ∀ {B : Scheme.{u}} (X : Over B) (d : ℕ), Laws X d
def presheafType := ∀ {B : Scheme.{u}} (X : Over B) (d : ℕ),
  Laws X d → (Over B)ᵒᵖ ⥤ Type u
def affineCriterion : Prop := ∀ {Y S : Scheme.{u}} (p : Y ⟶ S) (d : ℕ),
  Degree p d ↔ AffineDegree p d
def idealDescription : Prop := ∀ {B : Scheme.{u}} (X : Over B) (d : ℕ) (T : Over B),
  ∃ e : Family X d T ≃ Ideals X d T, ∀ I, (e I).val = I.val
def universalType := ∀ {B : Scheme.{u}} (X : Over B) (d : ℕ) (h : Laws X d)
  (H : Over B), (presheaf X d h).RepresentableBy H → Family X d H
def classifies : Prop := ∀ {B : Scheme.{u}} (X : Over B) (d : ℕ) (h : Laws X d)
    (H : Over B) (r : (presheaf X d h).RepresentableBy H) (T : Over B) (f : T ⟶ H),
    (show Family X d T from r.homEquiv f).val =
      inverseIdeal X f (universal X d h H r).val
end Specs.GeoVolumeTwo.HilbFunctor
