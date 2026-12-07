import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedSubschemes

/-! Base change of open and closed immersions (M02). -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace Specs.SchemeFoundations.BaseChangeImmersions

open Specs.SchemeFoundations.ClosedSubschemes (quotientImmersion)

/-- The base-changed open immersion is the inclusion with the restricted structure sheaf. -/
def open_base_change : Prop :=
  ∀ {Z X Y : Scheme.{u}} (i : Z ⟶ X) [IsOpenImmersion i] (g : Y ⟶ X),
    IsOpenImmersion (pullback.snd i g) ∧
    ∃ e : pullback i g ≅ (g ⁻¹ᵁ i.opensRange).toScheme,
      e.hom ≫ (g ⁻¹ᵁ i.opensRange).ι = pullback.snd i g

/-- A closed immersion remains closed over an arbitrary new base. -/
def closed_base_change : Prop :=
  ∀ {Z X Y : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (g : Y ⟶ X),
    IsClosedImmersion (pullback.snd i g)

/-- The canonical tensor comparison, over the new base ring with its right tensor action. -/
def quotient_tensor_comparison : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (I : Ideal A),
    letI : Algebra A B := f.hom.toAlgebra
    letI : Algebra B ((A ⧸ I) ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
    ∃ e : (A ⧸ I) ⊗[A] B ≃ₐ[B] B ⧸ I.map f.hom,
      (∀ a : A, ∀ b : B,
        e (Ideal.Quotient.mk I a ⊗ₜ[A] b) = Ideal.Quotient.mk (I.map f.hom) (f a * b)) ∧
      (∀ b : B, e.symm (Ideal.Quotient.mk (I.map f.hom) b) = 1 ⊗ₜ[A] b)

/-- The spectrum of the quotient by the extended ideal is the affine pullback,
with the two projections induced by the canonical ring maps. -/
def affine_closed_base_change : Prop :=
  ∀ {A B : CommRingCat.{u}} (f : A ⟶ B) (I : Ideal A),
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Ideal.quotientMap (I.map f.hom) f.hom Ideal.le_comap_map)))
      (quotientImmersion B (I.map f.hom))
      (quotientImmersion A I)
      (Spec.map f)

end Specs.SchemeFoundations.BaseChangeImmersions
