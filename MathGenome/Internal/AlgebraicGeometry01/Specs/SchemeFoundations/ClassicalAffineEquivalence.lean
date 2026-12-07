import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineSets
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

open CategoryTheory Opposite TopologicalSpace
open Specs.SchemeFoundations.ClassicalAffineSets AlgebraicSet

noncomputable section

namespace Specs.SchemeFoundations.ClassicalAffineEquivalence

universe u v

variable {k : Type u} [Field k] {n m l : ℕ}
variable {Z : AlgebraicSet k n} {W : AlgebraicSet k m} {T : AlgebraicSet k l}

/-- The class of the (i)-th ambient coordinate in the coordinate ring. -/
def coordinate (Z : AlgebraicSet k n) (i : Fin n) : Z.CoordinateRing :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The criterion is stated for every choice of finite-dimensional embeddings. -/
def RegularIffCoordinates : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n m : ℕ}
    {Z : AlgebraicSet k n} {W : AlgebraicSet k m} (f : Z.Points → W.Points),
    IsRegularMap f ↔
      ∀ i : Fin m, IsRegular (⊤ : Opens Z.Points) (fun x => (f x.val).val i)

/-- Realization for a specified polynomial presentation, with the isomorphism
characterized by its values on the image of the presenting polynomial ring. -/
def PresentationRealization : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [Algebra k A]
    [IsReduced A] {n : ℕ} (φ : MvPolynomial (Fin n) k →ₐ[k] A) (_ : Function.Surjective φ),
    let J := RingHom.ker φ
    J.IsRadical ∧
      ∃ e : (AlgebraicSet.ofIdeal J).CoordinateRing ≃ₐ[k] A,
        ∀ p : MvPolynomial (Fin n) k, e (Ideal.Quotient.mk _ p) = φ p

/-- Every reduced finite-type algebra, including a subsingleton ring, has such
a realization. -/
def EveryReducedFiniteTypeAlgebra : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (A : Type v) [CommRing A] [Algebra k A]
    [IsReduced A] [Algebra.FiniteType k A],
    ∃ (n : ℕ) (φ : MvPolynomial (Fin n) k →ₐ[k] A), Function.Surjective φ ∧
      let J := RingHom.ker φ
      J.IsRadical ∧
        ∃ e : (AlgebraicSet.ofIdeal J).CoordinateRing ≃ₐ[k] A,
          ∀ p : MvPolynomial (Fin n) k, e (Ideal.Quotient.mk _ p) = φ p

/-- Classical affine algebraic sets in all finite ambient dimensions. -/
structure AffineSetCat (k : Type u) [Field k] where
  dimension : ℕ
  algebraicSet : AlgebraicSet k dimension

instance : Category (AffineSetCat k) where
  Hom Z W := RegularMap Z.algebraicSet W.algebraicSet
  id Z := RegularMap.id Z.algebraicSet
  comp f g := RegularMap.comp g f
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

/-- The full subcategory of reduced, finite-type commutative (k)-algebras. -/
def reducedFiniteType (k : Type u) [Field k] : ObjectProperty (CommAlgCat.{v} k) :=
  fun A => IsReduced A ∧ Algebra.FiniteType k A

abbrev ReducedFiniteTypeAlgCat (k : Type u) [Field k] :=
  (reducedFiniteType.{u, v} k).FullSubcategory

/-- The coordinate ring, viewed as a reduced finite-type algebra. -/
def coordinateAlgebra (Z : AffineSetCat k) : ReducedFiniteTypeAlgCat.{u, u} k :=
  ⟨CommAlgCat.of k Z.algebraicSet.CoordinateRing, by
    constructor
    · apply (Ideal.isRadical_iff_quotient_reduced
        (MvPolynomial.vanishingIdeal k Z.algebraicSet.carrier)).mp
      intro p hp x hx
      obtain ⟨d, hd⟩ := Ideal.mem_radical_iff.mp hp
      apply eq_zero_of_pow_eq_zero (n := d)
      rw [← map_pow]
      exact hd x hx
    · infer_instance⟩

/-- The map on hom-sets is characterized by pointwise evaluation, and is
compatible with identities and reverse composition. -/
structure CoordinatePullbacks (k : Type u) [Field k] where
  homEquiv : ∀ {n m : ℕ} (Z : AlgebraicSet k n) (W : AlgebraicSet k m),
    RegularMap Z W ≃ (W.CoordinateRing →ₐ[k] Z.CoordinateRing)
  eval_homEquiv : ∀ {n m : ℕ} {Z : AlgebraicSet k n} {W : AlgebraicSet k m}
    (f : RegularMap Z W) (x : Z.Points) (a : W.CoordinateRing),
    eval x (homEquiv Z W f a) = eval (f x) a
  homEquiv_id : ∀ {n : ℕ} (Z : AlgebraicSet k n),
    homEquiv Z Z (RegularMap.id Z) = AlgHom.id k Z.CoordinateRing
  homEquiv_comp : ∀ {n m l : ℕ} {Z : AlgebraicSet k n} {W : AlgebraicSet k m}
    {T : AlgebraicSet k l} (f : RegularMap Z W) (g : RegularMap W T),
    homEquiv Z T (RegularMap.comp g f) =
      (homEquiv Z W f).comp (homEquiv W T g)

/-- The contravariant coordinate-ring functor, with pointwise pullback on maps. -/
def coordinateFunctor (p : CoordinatePullbacks k) :
    (AffineSetCat k)ᵒᵖ ⥤ ReducedFiniteTypeAlgCat.{u, u} k where
  obj Z := coordinateAlgebra Z.unop
  map {Z W} f := ObjectProperty.homMk
    (CommAlgCat.ofHom (p.homEquiv W.unop.algebraicSet Z.unop.algebraicSet f.unop))
  map_id Z := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact p.homEquiv_id Z.unop.algebraicSet
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    exact p.homEquiv_comp g.unop f.unop

/-- The hom-set bijections assemble into an antiequivalence with reduced
finite-type (k)-algebras. -/
def AffineDuality : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k],
    ∃ (p : CoordinatePullbacks k) (e : (AffineSetCat k)ᵒᵖ ≌ ReducedFiniteTypeAlgCat.{u, u} k),
      e.functor = coordinateFunctor p

end Specs.SchemeFoundations.ClassicalAffineEquivalence
