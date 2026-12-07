import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-! The affine fibre product for the algebra structures induced by two ring maps. -/

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open Algebra.TensorProduct (includeLeftRingHom includeRight)

universe u

namespace Specs.SchemeFoundations.AffineFiberProducts

variable {R A B : CommRingCat.{u}}

/-- The tensor product uses the given structural maps. -/
noncomputable abbrev tensorSpectrum (f : R ⟶ A) (g : R ⟶ B) : Scheme.{u} :=
  letI : Algebra R A := f.hom.toAlgebra
  letI : Algebra R B := g.hom.toAlgebra
  Spec (CommRingCat.of (A ⊗[R] B))

noncomputable abbrev fst (f : R ⟶ A) (g : R ⟶ B) : tensorSpectrum f g ⟶ Spec A :=
  letI : Algebra R A := f.hom.toAlgebra
  letI : Algebra R B := g.hom.toAlgebra
  Spec.map (CommRingCat.ofHom (includeLeftRingHom (R := R) (A := A) (B := B)))

noncomputable abbrev snd (f : R ⟶ A) (g : R ⟶ B) : tensorSpectrum f g ⟶ Spec B :=
  letI : Algebra R A := f.hom.toAlgebra
  letI : Algebra R B := g.hom.toAlgebra
  Spec.map (CommRingCat.ofHom (includeRight : B →ₐ[R] A ⊗[R] B).toRingHom)

/-- Pairs of maps from a test scheme that agree over the base spectrum. -/
def CompatiblePair (f : R ⟶ A) (g : R ⟶ B) (T : Scheme.{u}) :=
  { p : (T ⟶ Spec A) × (T ⟶ Spec B) // p.1 ≫ Spec.map f = p.2 ≫ Spec.map g }

noncomputable def CompatiblePair.precomp {f : R ⟶ A} {g : R ⟶ B} {S T : Scheme.{u}}
    (k : S ⟶ T) (p : CompatiblePair f g T) : CompatiblePair f g S :=
  ⟨(k ≫ p.1.1, k ≫ p.1.2), by simp only [Category.assoc, p.2]⟩

def isPullbackType : Prop :=
  ∀ {R A B : CommRingCat.{u}} (f : R ⟶ A) (g : R ⟶ B),
    IsPullback (fst f g) (snd f g) (Spec.map f) (Spec.map g)

/-- The bijection is given by the projections and is natural in every test scheme. -/
def homEquivType : Prop :=
  ∀ {R A B : CommRingCat.{u}} (f : R ⟶ A) (g : R ⟶ B),
    ∃ E : ∀ T : Scheme.{u}, (T ⟶ tensorSpectrum f g) ≃ CompatiblePair f g T,
      (∀ (T : Scheme.{u}) (h : T ⟶ tensorSpectrum f g),
        (E T h).1 = (h ≫ fst f g, h ≫ snd f g)) ∧
      (∀ {S T : Scheme.{u}} (k : S ⟶ T) (h : T ⟶ tensorSpectrum f g),
        E S (k ≫ h) = CompatiblePair.precomp k (E T h))

end Specs.SchemeFoundations.AffineFiberProducts
