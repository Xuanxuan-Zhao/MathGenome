import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass

/-! The quotient of the absolute tensor total by the images from the two subspaces. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace Top03Specs.TensorQuotient

open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202.ThomClass (Chain TensorTotal totalTensorComplex totalTensorMap)
open P202Specs.AlexanderWhitney (Diagonal)

universe u v
variable (R : Type u) [CommRing R]

abbrev absoluteTotal (P Q : Pair.{v}) :=
  totalTensorComplex R (complex R R P.space) (complex R R Q.space)

abbrev relativeTotal (P Q : Pair.{v}) :=
  totalTensorComplex R (nonnegative R R P) (nonnegative R R Q)

abbrev leftInclusion (P Q : Pair.{v}) :=
  totalTensorMap R (chainMap R R P.inclusion) (𝟙 (complex R R Q.space))

abbrev rightInclusion (P Q : Pair.{v}) :=
  totalTensorMap R (𝟙 (complex R R P.space)) (chainMap R R Q.inclusion)

/-- The image of this map is the sum of the two tensor subcomplex images. -/
def sumInclusion (P Q : Pair.{v}) := biprod.desc (leftInclusion R P Q) (rightInclusion R P Q)

abbrev tensorQuotient (P Q : Pair.{v}) := cokernel (sumInclusion R P Q)

abbrev quotientProjection (P Q : Pair.{v}) := cokernel.π (sumInclusion R P Q)

abbrev tensorProjection (P Q : Pair.{v}) :=
  totalTensorMap R (projection (chainFunctor R R) P) (projection (chainFunctor R R) Q)

abbrev absoluteMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :=
  totalTensorMap R (chainMap R R f.map) (chainMap R R g.map)

abbrev relativeTotalMap {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :=
  totalTensorMap R (relativeMap (chainFunctor R R) f) (relativeMap (chainFunctor R R) g)

/-- The finite product used by the tensor total represents the diagonal direct sum. -/
def tensorDirectSumEquiv (K L : Chain.{u,v} R) (n : ℕ) :
    TensorTotal R K L n ≃ₗ[R] ⨁ i : Diagonal n, K.X i.val.1 ⊗[R] L.X i.val.2 :=
  (DirectSum.linearEquivFunOnFintype R _ _).symm

/-- A comparison uses the actual quotient maps and is natural for all pair maps. -/
structure Comparison where
  iso (P Q : Pair.{v}) : tensorQuotient R P Q ≅ relativeTotal R P Q
  projection (P Q : Pair.{v}) :
    quotientProjection R P Q ≫ (iso P Q).hom = tensorProjection R P Q
  map {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    tensorQuotient R P Q ⟶ tensorQuotient R P' Q'
  map_projection {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    quotientProjection R P Q ≫ map f g = absoluteMap R f g ≫ quotientProjection R P' Q'
  naturality {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') :
    map f g ≫ (iso P' Q').hom = (iso P Q).hom ≫ relativeTotalMap R f g

def comparison_type : Prop :=
  ∀ (R : Type u) [CommRing R], Nonempty (Comparison.{u,v} R)

def pureTensor_type : Prop :=
  ∀ (R : Type u) [CommRing R] (e : Comparison.{u,v} R) (P Q : Pair.{v})
    (n : ℕ) (i : Diagonal n) (a : (complex R R P.space).X i.val.1)
    (b : (complex R R Q.space).X i.val.2),
    (e.iso P Q).hom.f n ((quotientProjection R P Q).f n (Pi.single i (a ⊗ₜ[R] b))) =
      Pi.single i
        (((projection (chainFunctor R R) P).f i.val.1) a ⊗ₜ[R]
          ((projection (chainFunctor R R) Q).f i.val.2) b)

def absoluteTotal_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P Q : Pair.{v}),
    absoluteTotal R P Q = P202Specs.AlexanderWhitney.tensorComplex R P.space Q.space

def absoluteMap_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q') (n : ℕ),
    (absoluteMap R f g).f n =
      ModuleCat.ofHom (P202Specs.AlexanderWhitney.totalMap R f.map g.map n)

end Top03Specs.TensorQuotient
