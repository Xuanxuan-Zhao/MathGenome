import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.TwistedLocalGenerator
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.CompactOrientation

/-! The ordinary and twisted fundamental classes and their actual local restrictions. -/

open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.TwistedLocalGenerator (CoverLocal TwistedLocal deleted IsCanonical)

universe u

noncomputable section

namespace Top03Specs.TwistedFundamentalClass

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

abbrev TwistedHomology (A : Manifold n M) (j : ℤ) :=
  (Top03Specs.LocalSingular.chains (orientation A)).homology j

abbrev CoverHomology (A : Manifold n M) (j : ℤ) :=
  P202Specs.SingularChains.homology ℤ ℤ (coverSpace A) j

abbrev signedInclusion (D : AbsoluteData A) (j : ℤ) :
    TwistedHomology A j →ₗ[ℤ] CoverHomology A j :=
  (homologyMap D.maps.i j).hom

abbrev coverRestriction (A : Manifold n M) (x : M) :
    CoverHomology A (n : ℤ) →ₗ[ℤ] CoverLocal A x :=
  (homologyMap (projection (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ)
    (coverPair A (deleted x))) (n : ℤ)).hom

abbrev twistedRestriction (A : Manifold n M) (x : M) :
    TwistedHomology A (n : ℤ) →ₗ[ℤ] TwistedLocal A x :=
  (homologyMap (Top03Specs.LocalSingular.chainProjection (localPair M x) (orientation A))
    (n : ℤ)).hom

/-- The actual point restrictions of an ordinary absolute homology class. -/
def ordinaryLocalValues {X : Type u} [TopologicalSpace X] (n : ℕ) :
    P202Specs.SingularChains.homology ℤ ℤ (TopCat.of X) (n : ℤ) →
      ((x : (Set.univ : Set X)) → LocalGroup ℤ X x.val n) :=
  P202Specs.CompactOrientation.localRestrictions ℤ Set.univ n ∘
    P202Specs.CompactOrientation.absoluteToSupported ℤ X n

/-- On a compact oriented manifold this selects the ordinary fundamental class
by its prescribed local values. -/
def ordinaryClass {A' : Manifold n (IntegralCover A)} (o : Orientation ℤ A') :
    CoverHomology A (n : ℤ) :=
  Function.invFun (ordinaryLocalValues n) (fun z => o.val z.val)

/-- The twisted fundamental class is the preimage of the ordinary cover class
under the signed inclusion. The specification below asserts existence and
uniqueness of that preimage for the tautological orientation. -/
def fundamentalClass (D : AbsoluteData A) {A' : Manifold n (IntegralCover A)}
    (o : Orientation ℤ A') : TwistedHomology A (n : ℤ) :=
  Function.invFun (signedInclusion D (n : ℤ)) (ordinaryClass (A := A) o)

namespace Expected

def fundamentalClassType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (_D : AbsoluteData A) {A' : Manifold n (IntegralCover A)} (_o : Orientation ℤ A'),
    TwistedHomology A (n : ℤ)

def fundamentalClassValue : fundamentalClassType.{u} := @fundamentalClass.{u}

/-- Every base manifold in the theorem has the signed inclusion and tautologically
oriented cover used to state the normalization. -/
def dataExist : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (A : Manifold n M), ∃ D : AbsoluteData A, ∃ A' : Manifold n (IntegralCover A),
      A'.atlas = OrientedCoverManifold.liftedAtlas A ∧
        ∃ o : Orientation ℤ A', OrientedCoverManifold.LiftsGenerator A D.projectionContinuous o.val

def fundamental : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {A : Manifold n M} (D : AbsoluteData A) {A' : Manifold n (IntegralCover A)}
    (o : Orientation ℤ A'), A'.atlas = OrientedCoverManifold.liftedAtlas A →
    OrientedCoverManifold.LiftsGenerator A D.projectionContinuous o.val →
      (∀ z, ordinaryLocalValues n (ordinaryClass (A := A) o) z = o.val z.val) ∧
      (homologyMap D.maps.p (n : ℤ)).hom (ordinaryClass (A := A) o) = 0 ∧
      signedInclusion D (n : ℤ) (fundamentalClass D o) = ordinaryClass (A := A) o ∧
      ∀ a, signedInclusion D (n : ℤ) a = ordinaryClass (A := A) o →
        a = fundamentalClass D o

def localNormalization : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    {A : Manifold n M} (D : AbsoluteData A) {A' : Manifold n (IntegralCover A)}
    (o : Orientation ℤ A'), A'.atlas = OrientedCoverManifold.liftedAtlas A →
    OrientedCoverManifold.LiftsGenerator A D.projectionContinuous o.val →
      ∀ (x : M) (R : RelativeData D (deleted x)),
        IsCanonical R o.val (twistedRestriction A x (fundamentalClass D o)) ∧
        IsGenerator ℤ (twistedRestriction A x (fundamentalClass D o))

def aboveDimension : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (A : Manifold n M) (j : ℤ), (n : ℤ) < j → Limits.IsZero (TwistedHomology A j)

end Expected
end Top03Specs.TwistedFundamentalClass
