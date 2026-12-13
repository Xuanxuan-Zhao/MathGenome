import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiFundamental
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.PoincareDuality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory AlgebraicGeometry HomologicalComplex
open scoped TensorProduct
open P202Specs.AlexanderWhitney
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open P202Specs.CohomologyPairs P202Specs.CompactSupport P202Specs.PoincareDuality
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.Dual
open Fundamental

abbrev full (X : Variety) := supportedPair (Points X) Set.univ
abbrev Co (P : Pair.{0}) (p : ℤ) := ordinaryCohomology ℚ ℚ P.space p
abbrev projective (X : Variety) :=
  Specs.SchemeFoundations.ClassicalProjectiveMorphisms.ClassicallyProjective X.hom

def models : Prop :=
  ∀ X : Variety, projective X → good X ∧ ∃ M : Model X (full X), ∀ t, M.incl t = t

/-- One dimension at a time, with no connectedness or nonemptiness requirement. -/
structure PD {X : Variety} {P : Pair.{0}} (M : Model X P) (n : ℕ) where
  empty : IsEmpty P.sub
  top : H P (2*n : ℕ)
  positive : Positive M n top
  manifold : Manifold (2*n) P.space
  orientation : Orientation ℚ manifold
  localValue : ∀ t, orientation.val (M.incl t) = valueAt M n top t
  data : DualityData.{0,0} ℚ
  dual : ∀ p : ℤ, Co P p ≃ₗ[ℚ] H P (((2*n : ℕ) : ℤ)-p)
  compact : ∀ (p : ℤ) a, dual p (forgetSupport ℚ P.space p a) =
    homologyMap (RelativeSingularChains.projection (ordinaryFunctor ℚ ℚ) P) _
      (data.D (2*n) P.space manifold orientation p a)
  cap : ∀ (A : CapProducts.PairProducts.{0,0} ℚ) (p : ℕ) a,
    dual p a = A.absolute P p (2*n : ℕ) (a ⊗ₜ[ℚ] top)

def duality : Prop :=
  ∀ (X : Variety) (P : Pair.{0}) (M : Model X P) (n : ℕ),
    good X → SmoothOfRelativeDimension n X.hom → IsEmpty P.sub → Nonempty (PD M n)

variable {X Y Z : Variety} {P Q : Pair.{0}} {M : Model X P} {N : Model Y Q} {n m : ℕ}

def shift (P : Pair.{0}) {i j : ℤ} (h : i = j) : H P i ≃ₗ[ℚ] H P j :=
  h ▸ LinearEquiv.refl ℚ (H P i)

def PD.atDegree (D : PD M n) (j : ℤ) : Co P (((2*n : ℕ) : ℤ)-j) ≃ₗ[ℚ] H P j :=
  (D.dual _).trans (shift P (by omega))

def pushforward : Prop :=
  ∀ {X Y : Variety} {P Q : Pair.{0}} {M : Model X P} {N : Model Y Q}
    {n m : ℕ} (D : PD M n) (E : PD N m) (f : P ⟶ Q) (j : ℤ),
    ∃! g : Co P (((2*n : ℕ) : ℤ)-j) →ₗ[ℚ] Co Q (((2*m : ℕ) : ℤ)-j),
      ∀ a, E.atDegree j (g a) = Betti.push f j (D.atDegree j a)

def cycleClass : Prop :=
  ∀ {X : Variety} {P : Pair.{0}} {M : Model X P} {n : ℕ} (D : PD M n)
    (d : ℕ) (I : Type) (F : I → Component P d),
    ∃! cl : (I →₀ ℚ) →ₗ[ℚ] Co P (((2*n : ℕ) : ℤ)-(2*d : ℕ)),
      ∀ i a, ∃ z, Positive (F i).model d z ∧
        D.atDegree (2*d : ℕ) (cl (Finsupp.single i a)) =
          a • Betti.push (F i).inclusion (2*d : ℕ) z

def products : Prop :=
  ∀ {X Y Z : Variety} (f : Z ⟶ X) (g : Z ⟶ Y) {P Q : Pair.{0}}
    {M : Model X P} {N : Model Y Q} {L : Model Z (box P Q).unionPair}
    {n m : ℕ} (D : PD M n) (E : PD N m) (F : PD L (n+m)),
    good X → good Y → good Z → SmoothOfRelativeDimension n X.hom →
    SmoothOfRelativeDimension m Y.hom → SmoothOfRelativeDimension (n+m) Z.hom →
    IsPullback f.left g.left X.hom Y.hom →
    (∀ t, L.incl t = (M.incl (Analytification.push f t),N.incl (Analytification.push g t))) →
    ∀ C : Cross.{0}, HEq (cross C P Q (2*n) (2*m) D.top E.top) F.top ∧
    ∀ (R : CupProduct.NaturalCohomologyRing.{0,0} ℚ) (p q k l : ℕ),
      ∀ (hp : p+k = 2*n) (hq : q+l = 2*m), ∀ (a : Co P p) (b : Co Q q),
      HEq (F.dual (p+q : ℕ) ((R.ring (productSpace P.space Q.space)).product p q
        (CupProduct.hPullback ℚ (firstProjection P.space Q.space) p a)
        (CupProduct.hPullback ℚ (secondProjection P.space Q.space) q b)))
        (((-1 : ℚ)^(q*k)) • cross C P Q k l
          (shift P (by omega) (D.dual p a)) (shift Q (by omega) (E.dual q b)))

end GeoVolumeTwo.Betti.Dual
