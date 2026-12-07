import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineFiberProducts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations.FiberProductRestrictions

/-- The product of two open subschemes is the corresponding open intersection. -/
def open_fiber_product : Prop :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (U : X.Opens) (V : Y.Opens),
    let W := pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V
    ∃! e : W.toScheme ≅ pullback (U.ι ≫ f) (V.ι ≫ g),
      e.hom ≫ pullback.fst _ _ ≫ U.ι = W.ι ≫ pullback.fst f g ∧
      e.hom ≫ pullback.snd _ _ ≫ V.ι = W.ι ≫ pullback.snd f g

/-- Restricting both factors to an open of the base restricts the fibre product
to the inverse image of that open. -/
def fiber_product_over_open : Prop :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (W : S.Opens),
    let P := (pullback.fst f g ≫ f) ⁻¹ᵁ W
    ∃! e : P.toScheme ≅ pullback (f ∣_ W) (g ∣_ W),
      e.hom ≫ pullback.fst _ _ ≫ (f ⁻¹ᵁ W).ι = P.ι ≫ pullback.fst f g ∧
      e.hom ≫ pullback.snd _ _ ≫ (g ⁻¹ᵁ W).ι = P.ι ≫ pullback.snd f g

/-- The two parenthesizations of an iterated fibre product have the same three projections. -/
def reassociate_fiber_product : Prop :=
  ∀ {X Y Z S T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Y ⟶ T) (k : Z ⟶ T),
    ∃! e : pullback (pullback.snd f g ≫ h) k ≅ pullback f (pullback.fst h k ≫ g),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst f g ∧
      e.hom ≫ pullback.snd _ _ ≫ pullback.fst h k =
        pullback.fst _ _ ≫ pullback.snd f g ∧
      e.hom ≫ pullback.snd _ _ ≫ pullback.snd h k = pullback.snd _ _

/-- Reassociation commutes with the projection maps from a further base change
of the last factor. -/
def reassociate_fiber_product_natural : Prop :=
  ∀ {X Y Z S T Z' : Scheme.{u}}
    (f : X ⟶ S) (g : Y ⟶ S) (h : Y ⟶ T) (k : Z ⟶ T) (m : Z' ⟶ Z),
    let r := pullback.map h (m ≫ k) h k (𝟙 Y) m (𝟙 T) (by simp) (by simp)
    let left := pullback.map (pullback.snd f g ≫ h) (m ≫ k) (pullback.snd f g ≫ h) k
      (𝟙 (pullback f g)) m (𝟙 T) (by simp) (by simp)
    let right := pullback.map f (pullback.fst h (m ≫ k) ≫ g) f (pullback.fst h k ≫ g)
      (𝟙 X) r (𝟙 S) (by simp) (by simp [r])
    (pullbackAssoc f g h (m ≫ k)).hom ≫ right = left ≫ (pullbackAssoc f g h k).hom

/-- Base change of a product is the product of the base changes over the new base. -/
def base_change_fiber_product : Prop :=
  ∀ {X Y S T : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (k : T ⟶ S),
    let l := pullback.fst f g ≫ f
    ∃! e : pullback l k ≅ pullback (pullback.snd f k) (pullback.snd g k),
      e.hom ≫ pullback.fst _ _ ≫ pullback.fst f k = pullback.fst l k ≫ pullback.fst f g ∧
      e.hom ≫ pullback.snd _ _ ≫ pullback.fst g k = pullback.fst l k ≫ pullback.snd f g ∧
      e.hom ≫ pullback.fst _ _ ≫ pullback.snd f k = pullback.snd l k

/-- Successive base changes have the same projections as base change along the composite. -/
def compose_base_changes : Prop :=
  ∀ {X S T U : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (h : U ⟶ T),
    ∃! e : pullback (pullback.snd f g) h ≅ pullback f (h ≫ g),
      e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst f g ∧
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _

/-- Combining three successive base changes in either order gives the same comparison. -/
def compose_base_changes_assoc : Prop :=
  ∀ {X S T U V : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (h : U ⟶ T) (k : V ⟶ U),
    let c := pullbackLeftPullbackSndIso f g h
    let m := pullback.map (pullback.snd (pullback.snd f g) h) k
      (pullback.snd f (h ≫ g)) k c.hom (𝟙 V) (𝟙 U)
      (by simp [c])
      (by simp only [Category.comp_id, Category.id_comp])
    m ≫ (pullbackLeftPullbackSndIso f (h ≫ g) k).hom ≫
        (pullback.congrHom rfl (Category.assoc k h g).symm).hom =
      (pullbackLeftPullbackSndIso (pullback.snd f g) h k).hom ≫
        (pullbackLeftPullbackSndIso f g (k ≫ h)).hom

/-- A base change along an arbitrary scheme morphism preserves affineness. -/
def affine_base_change : Prop :=
  ∀ {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S), IsAffineHom f →
    IsAffineHom (pullback.snd f g)

open Specs.SchemeFoundations.AffineFiberProducts in
/-- On any compatible pair of affine charts, the restricted pullback is the
spectrum of the tensor product with both of its canonical projections. -/
def affine_base_change_chart : Prop :=
  ∀ {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (U : S.Opens) (V : T.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    {R A R' : CommRingCat.{u}} (a : R ⟶ A) (b : R ⟶ R')
    (eU : U.toScheme ≅ Spec R) (eA : (f ⁻¹ᵁ U).toScheme ≅ Spec A)
    (eV : V.toScheme ≅ Spec R'),
    eA.hom ≫ Spec.map a = (f ∣_ U) ≫ eU.hom →
    eV.hom ≫ Spec.map b = g.resLE U V hV ≫ eU.hom →
    let P := pullback.snd f g ⁻¹ᵁ V
    ∃! e : tensorSpectrum a b ≅ P.toScheme,
      e.hom ≫ P.ι ≫ pullback.fst f g = fst a b ≫ eA.inv ≫ (f ⁻¹ᵁ U).ι ∧
      e.hom ≫ (pullback.snd f g ∣_ V) = snd a b ≫ eV.inv

end Specs.SchemeFoundations.FiberProductRestrictions
