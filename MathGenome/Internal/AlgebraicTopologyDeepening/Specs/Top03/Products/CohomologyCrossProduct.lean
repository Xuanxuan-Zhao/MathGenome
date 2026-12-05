import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.QuotientEZ
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ExcisionMayerVietoris

/-! The cohomological exterior product and its tensor cocycle description. -/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open scoped TensorProduct
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.RelativeCupProduct P202Specs.CupProduct P202Specs.AlexanderWhitney
open P202.ThomClass (Chain TensorTotal totalTensorComplex)
open Top03.Products.Expected (productSubspaces productPairMap fstPairMap sndPairMap)
open Top03Specs.TensorQuotient (relativeTotal)

namespace Top03Specs.CohomologyCrossProduct

universe u v

variable (R : Type u) [CommRing R]

abbrev ProductType :=
  ∀ (P Q : Pair.{v}), IsOpen P.subspace → IsOpen Q.subspace → ∀ p q : ℕ,
    HR R P p ⊗[R] HR R Q q →ₗ[R] HR R (productSubspaces P Q).unionPair (p+q)

/-- The product is the native relative cup of the two projection pullbacks. -/
def product : ProductType.{u,v} R := fun P Q hP hQ p q =>
  (P202.RelativeCupProduct.cupProductOfComparison R P202.RelativeCupProduct.comparison).product
    (productSubspaces P Q) ⟨hP.preimage continuous_fst, hQ.preimage continuous_snd⟩ p q ∘ₗ
      TensorProduct.map (relativePullback R (fstPairMap P Q) p)
        (relativePullback R (sndPairMap P Q) q)

def product_type := ∀ (R : Type u) [CommRing R], ProductType.{u,v} R
abbrev product_value := @product

def naturality_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P P' Q Q' : Pair.{v}} (f : P ⟶ P') (g : Q ⟶ Q')
    (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace)
    (hP' : IsOpen P'.subspace) (hQ' : IsOpen Q'.subspace)
    (p q : ℕ) (a : HR R P' p) (b : HR R Q' q),
    relativePullback R (productPairMap f g).unionMap (p+q)
      (product R P' Q' hP' hQ' p q (a ⊗ₜ[R] b)) =
    product R P Q hP hQ p q (relativePullback R f p a ⊗ₜ[R] relativePullback R g q b)

def absolute_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P Q : Pair.{v})
    (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) (p q : ℕ)
    (a : HR R P p) (b : HR R Q q)
    (ordinaryRing : CohomologyRing R (productSubspaces P Q).space),
    forget R (productSubspaces P Q).unionPair (p+q)
      (product R P Q hP hQ p q (a ⊗ₜ[R] b)) =
    ordinaryRing.product p q
      (hPullback R (firstProjection P.space Q.space) p (forget R P p a))
      (hPullback R (secondProjection P.space Q.space) q (forget R Q q b))

/-- Evaluation on the one specified bidegree of the total complex. -/
def tensorCochain (K L : Chain.{u,v} R) (p q n : ℕ) (h : p+q = n)
    (a : K.X p →ₗ[R] R) (b : L.X q →ₗ[R] R) : TensorTotal R K L n →ₗ[R] R :=
  ((LinearMap.mul' R R).comp (TensorProduct.map a b)).comp
    (LinearMap.proj (⟨(p,q), h⟩ : Diagonal n))

def tensorCochain_type := ∀ (R : Type u) [CommRing R] (K L : Chain.{u,v} R)
    (p q n : ℕ) (_ : p+q = n),
    (K.X p →ₗ[R] R) → (L.X q →ₗ[R] R) → TensorTotal R K L n →ₗ[R] R
abbrev tensorCochain_value := @tensorCochain

def tensorCochain_coboundary_type : Prop :=
  ∀ (R : Type u) [CommRing R] (K L : Chain.{u,v} R) (p q n : ℕ) (h : p+q = n)
    (a : K.X p →ₗ[R] R) (b : L.X q →ₗ[R] R),
    (tensorCochain R K L p q n h a b).comp ((totalTensorComplex R K L).d (n+1) n).hom =
      tensorCochain R K L (p+1) q (n+1) (by omega) (a.comp (K.d (p+1) p).hom) b +
      (-1 : ℤ)^p • tensorCochain R K L p (q+1) (n+1) (by omega) a (b.comp (L.d (q+1) q).hom)

/-- The canonical component isomorphism for the extension of a nonnegative complex. -/
def degreeIso (K : Chain.{u,v} R) (n : ℕ) :
    (K.extend (degreeEmbedding 0)).X (n : ℤ) ≅ K.X n :=
  K.extendXIso (degreeEmbedding 0) (by change (0 : ℤ) + n = n; omega)

/-- Lower a full relative cochain to the same relative chains in natural grading. -/
def lowerCochain (P : Pair.{v}) (n : ℕ)
    (a : (relativeCochains R R P).X (n : ℤ)) : (nonnegative R R P).X n →ₗ[R] R :=
  a.comp (((degreeIso R (nonnegative R R P) n).inv ≫
    (P202.CohomologyExcisionMV.relativeExtensionIso R P).hom.f (n : ℤ)).hom)

abbrev tensorDual (P Q : Pair.{v}) :=
  (dualComplexFunctor R R (ComplexShape.down ℤ)).obj
    (op (Top03Specs.QuotientEZ.relativeTensor R P Q))

/-- The unsigned tensor pairing, transported to the integer-graded dual. -/
def relativeTensorCochain (P Q : Pair.{v}) (p q : ℕ)
    (a : (relativeCochains R R P).X (p : ℤ)) (b : (relativeCochains R R Q).X (q : ℤ)) :
    (tensorDual R P Q).X ((p+q : ℕ) : ℤ) :=
  (tensorCochain R (nonnegative R R P) (nonnegative R R Q) p q (p+q) rfl
    (lowerCochain R P p a) (lowerCochain R Q q b)).comp
      (degreeIso R (relativeTotal R P Q) (p+q)).hom.hom

/-- Comparison on the actual sum quotient. The projection law fixes
the comparison's Alexander–Whitney map uniquely. -/
def represents_type : Prop :=
  ∀ (R : Type u) [CommRing R] (e : Top03Specs.QuotientEZ.Comparison.{u,v} R)
    (P Q : Pair.{v}) (hP : IsOpen P.subspace) (hQ : IsOpen Q.subspace) (p q : ℕ)
    (a : (relativeCochains R R P).cycles (p : ℤ)) (b : (relativeCochains R R Q).cycles (q : ℤ)),
    ∃ z : (tensorDual R P Q).cycles ((p+q : ℕ) : ℤ),
      (tensorDual R P Q).iCycles ((p+q : ℕ) : ℤ) z =
        relativeTensorCochain R P Q p q ((relativeCochains R R P).iCycles (p : ℤ) a)
          ((relativeCochains R R Q).iCycles (q : ℤ) b) ∧
      homologyMap (unionComparison R (productSubspaces P Q)) ((p+q : ℕ) : ℤ)
        (product R P Q hP hQ p q
          ((relativeCochains R R P).homologyπ (p : ℤ) a ⊗ₜ[R]
            (relativeCochains R R Q).homologyπ (q : ℤ) b)) =
      homologyMap ((dualComplexFunctor R R (ComplexShape.down ℤ)).map (e.aw P Q).op)
        ((p+q : ℕ) : ℤ) ((tensorDual R P Q).homologyπ ((p+q : ℕ) : ℤ) z)

end Top03Specs.CohomologyCrossProduct
