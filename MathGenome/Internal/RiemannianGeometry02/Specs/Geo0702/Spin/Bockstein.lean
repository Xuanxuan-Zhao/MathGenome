import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology
import Mathlib.Data.ZMod.Basic

noncomputable section

open CategoryTheory HomologicalComplex
open P202Specs.CohomologyPairs P202Specs.SingularChains

namespace Geo0702.Bockstein.Spec

universe w

abbrev Cochains (R : Type) [CommRing R] (X : TopCat.{w}) :=
  ordinaryCochains R R X

abbrev H (R : Type) [CommRing R] (X : TopCat.{w}) (n : ℤ) :=
  Cohomology.Spec.Absolute R X n

def moduloTwo : ℤ →+ ZMod 2 := (Int.castRingHom (ZMod 2)).toAddMonoidHom

def doubling : ℤ →+ ℤ where
  toFun a := 2 * a
  map_zero' := mul_zero _
  map_add' := mul_add _

def Reduces {X : TopCat.{w}} (n : ℕ) (b : (Cochains ℤ X).X (n : ℤ))
    (z : (Cochains (ZMod 2) X).X (n : ℤ)) : Prop :=
  ∀ s : Simplex X n, Cohomology.Spec.simplexValue X n z s =
    moduloTwo (Cohomology.Spec.simplexValue X n b s)

def IsHalfCoboundary {X : TopCat.{w}} (b : (Cochains ℤ X).X 2)
    (c : (Cochains ℤ X).cycles 3) : Prop :=
  ∀ s : Simplex X 3, doubling (Cohomology.Spec.simplexValue X 3 ((Cochains ℤ X).iCycles 3 c) s) =
    Cohomology.Spec.simplexValue X 3 ((Cochains ℤ X).d 2 3 b) s

def ReductionGraph (X : TopCat.{w}) (a : H ℤ X 2) (w₂ : H (ZMod 2) X 2) : Prop :=
  ∃ (b : (Cochains ℤ X).cycles 2) (z : (Cochains (ZMod 2) X).cycles 2),
    (Cochains ℤ X).homologyπ 2 b = a ∧ (Cochains (ZMod 2) X).homologyπ 2 z = w₂ ∧
      Reduces 2 ((Cochains ℤ X).iCycles 2 b) ((Cochains (ZMod 2) X).iCycles 2 z)

def BocksteinGraph (X : TopCat.{w}) (w₂ : H (ZMod 2) X 2) (a : H ℤ X 3) : Prop :=
  ∃ (z : (Cochains (ZMod 2) X).cycles 2) (b : (Cochains ℤ X).X 2)
    (c : (Cochains ℤ X).cycles 3),
    (Cochains (ZMod 2) X).homologyπ 2 z = w₂ ∧
      Reduces 2 b ((Cochains (ZMod 2) X).iCycles 2 z) ∧ IsHalfCoboundary b c ∧
      (Cochains ℤ X).homologyπ 3 c = a

/-- The graph characterizations fix the maps independently of a choice of construction.
The graph theorems ensure that the default branch is never used. -/
def graphValue {A : Type w} [Zero A] (P : A → Prop) : A :=
  open Classical in
  if h : ∃! a, P a then h.exists.choose else 0

def rho₂_type := ∀ X : TopCat.{w}, H ℤ X 2 → H (ZMod 2) X 2
def beta_type := ∀ X : TopCat.{w}, H (ZMod 2) X 2 → H ℤ X 3

def rho₂ : rho₂_type.{w} := fun X a => graphValue (ReductionGraph X a)
def beta : beta_type.{w} := fun X a => graphValue (BocksteinGraph X a)

def reductionMatching_type : Prop :=
  ∀ (F : Cohomology.Spec.CoefficientMaps.{0,w} moduloTwo) (X : TopCat.{w}) (a : H ℤ X 2),
    rho₂ X a = Cohomology.Spec.absoluteCoefficientMap moduloTwo F X 2 a

def coefficientExactness_type : Prop :=
  ∀ (F : Cohomology.Spec.CoefficientMaps.{0,w} doubling)
    (G : Cohomology.Spec.CoefficientMaps.{0,w} moduloTwo) (X : TopCat.{w}) (n : ℤ),
    Function.Injective ((F.absolute X).f n) ∧
      Function.Exact ((F.absolute X).f n) ((G.absolute X).f n) ∧
      Function.Surjective ((G.absolute X).f n)

def reductionGraph_type : Prop :=
  ∀ (X : TopCat.{w}) (a : H ℤ X 2), ∃! w₂, ReductionGraph X a w₂

def bocksteinGraph_type : Prop :=
  ∀ (X : TopCat.{w}) (w₂ : H (ZMod 2) X 2), ∃! a, BocksteinGraph X w₂ a

/-- Every integral lift of every representative gives the same class, using
the unique integral cocycle whose double is the coboundary of that lift. -/
def formula_type : Prop :=
  ∀ (X : TopCat.{w}) (z : (Cochains (ZMod 2) X).cycles 2) (b : (Cochains ℤ X).X 2),
    Reduces 2 b ((Cochains (ZMod 2) X).iCycles 2 z) →
    ∃! c : (Cochains ℤ X).cycles 3, IsHalfCoboundary b c ∧
      beta X ((Cochains (ZMod 2) X).homologyπ 2 z) = (Cochains ℤ X).homologyπ 3 c

def exactness_type : Prop :=
  ∀ (X : TopCat.{w}) (w₂ : H (ZMod 2) X 2), beta X w₂ = 0 ↔ ∃ a, rho₂ X a = w₂

def naturality_type : Prop :=
  ∀ {X Y : TopCat.{w}} (f : X ⟶ Y),
    (∀ a, Cohomology.Spec.pullback (ZMod 2) f 2 (rho₂ Y a) =
      rho₂ X (Cohomology.Spec.pullback ℤ f 2 a)) ∧
    (∀ w₂, Cohomology.Spec.pullback ℤ f 3 (beta Y w₂) =
      beta X (Cohomology.Spec.pullback (ZMod 2) f 2 w₂))

def additivity_type : Prop :=
  ∀ X : TopCat.{w},
    (rho₂ X 0 = 0 ∧ ∀ a b, rho₂ X (a + b) = rho₂ X a + rho₂ X b) ∧
    (beta X 0 = 0 ∧ ∀ a b, beta X (a + b) = beta X a + beta X b)

end Geo0702.Bockstein.Spec
