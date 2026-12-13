import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbFunctor
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveDegree
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.GeoVolumeTwo.LineMaps
open SchemeFoundations.LineBundleSpecs (unit IsLineBundle)

universe u
noncomputable section
namespace GeoVolumeTwo.Divisor
open Hilb
variable {B : Scheme.{u}} (X : Over B) {T U V : Over B}

/-- Scheme-theoretic inverse image on the changed ambient curve. -/
def inverse (f : U ⟶ T) (I : (space X T).IdealSheafData) :=
  I.comap (change X f)

lemma inverse_id (I : (space X T).IdealSheafData) : inverse X (𝟙 T) I = I := by
  have h : change X (𝟙 T) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [change, proj]
  rw [inverse, h, Scheme.IdealSheafData.comap_id]

lemma inverse_comp (f : U ⟶ T) (g : V ⟶ U) (I : (space X T).IdealSheafData) :
    inverse X (g ≫ f) I = inverse X g (inverse X f I) := by
  have h : change X (g ≫ f) = change X g ≫ change X f := by
    apply pullback.hom_ext <;> simp [change, proj]
  simp only [inverse, h, Scheme.IdealSheafData.comap_comp]

/-- Universal Cartier condition. Includes the identity and every fibre.
On each test scheme the ideal must locally have a nonzerodivisor generator. -/
def Relative (I : (space X T).IdealSheafData) : Prop :=
  ∀ {U : Over B} (f : U ⟶ T), IsEffectiveCartier (inverse X f I)

/-- Length of the geometric zero scheme in the H⁰ convention of CurveDegree.
The construction is used on smooth proper curves, where these fibres are finite. -/
def HasDegree (I : (space X T).IdealSheafData) (d : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ B)
    (f : Over.mk b ⟶ T),
    let J := inverse X f I
    cohomologyDimension (k := K) (J.subschemeι ≫ proj X (Over.mk b))
      (unit J.subscheme) 0 = d

/-- With no fixed degree, all relative divisors are allowed, including
families of different degrees on different open and closed pieces. -/
def Family (n : Option ℕ) (T : Over B) :=
  {I : (space X T).IdealSheafData // Relative X I ∧ ∀ d, n = some d → HasDegree X I d}

variable {n : Option ℕ}
def pull (f : U ⟶ T) (D : Family X n T) : Family X n U := by
  refine ⟨inverse X f D.val, ?_, ?_⟩
  · intro V g
    rw [← inverse_comp]
    exact D.property.1 _
  · intro d hd K _ _ b g
    have h := D.property.2 d hd K b (g ≫ f)
    rw [inverse_comp] at h
    exact h

/-- Defined uniformly in X, in particular for any proper smooth relative
curve, smooth proper field curves without connectedness, and projectiveSpace B 1. -/
def presheaf (n : Option ℕ) : (Over B)ᵒᵖ ⥤ Type u where
  obj T := Family X n T.unop
  map f := TypeCat.ofHom (pull X f.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro I
    exact Subtype.ext (inverse_id X I.val)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro I
    exact Subtype.ext (inverse_comp X f.unop g.unop I.val)

def effective (D : Family X n T) : EffectiveCartier (space X T) :=
  ⟨D.val, by simpa only [inverse_id] using D.property.1 (𝟙 T)⟩

/-- The negative twist and its inclusion into the structure sheaf.
Defines identifies the image ideal on every affine open. -/
def presentation (h : Specs.GeoVolumeTwo.LineMaps.cartier.{u}) (D : Family X n T) :=
  Classical.choose ((h _).2.1 (effective X D))

def twist (h : Specs.GeoVolumeTwo.LineMaps.cartier.{u})
    (l : SchemeFoundations.LineBundleSpecs.DualIsLineBundle.{u})
    (D : Family X n T) : LineBundle (space X T) :=
  ⟨dual (presentation X h D).M.val, l _ _ (presentation X h D).M.property⟩

def sectionOf (h : Specs.GeoVolumeTwo.LineMaps.cartier.{u})
    (l : SchemeFoundations.LineBundleSpecs.DualIsLineBundle.{u})
    (D : Family X n T) : Γ((twist X h l D).val, ⊤) :=
  asSection _ (presentation X h D).eval

end GeoVolumeTwo.Divisor

namespace Specs.GeoVolumeTwo.DivFamilies
open _root_.GeoVolumeTwo
open _root_.GeoVolumeTwo.Divisor
open SchemeFoundations.LineBundleSpecs (DualIsLineBundle)
variable {B : Scheme.{u}}

def presheafType := ∀ {B : Scheme.{u}} (X : Over B) (n : Option ℕ), (Over B)ᵒᵖ ⥤ Type u
def addition : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {T : Over B} {m n : Option ℕ}
    (D : Family X m T) (E : Family X n T),
    ∃ F : Family X none T, F.val = D.val * E.val ∧
      ∀ {U : Over B} (f : U ⟶ T), (pull X f F).val = (pull X f D).val * (pull X f E).val

def twistType := ∀ {B : Scheme.{u}} (X : Over B) {T : Over B} {n : Option ℕ}
  (_ : LineMaps.cartier.{u}) (_ : DualIsLineBundle.{u}) (_ : Family X n T),
  LineBundle (Hilb.space X T)
def sectionType := ∀ {B : Scheme.{u}} (X : Over B) {T : Over B} {n : Option ℕ}
  (h : LineMaps.cartier.{u}) (l : DualIsLineBundle.{u}) (D : Family X n T),
  Γ((twist X h l D).val, ⊤)
def canonical : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) {T : Over B} {n : Option ℕ}
    (h : LineMaps.cartier.{u}) (D : Family X n T),
    Defines (presentation X h D) (effective X D)
end Specs.GeoVolumeTwo.DivFamilies
