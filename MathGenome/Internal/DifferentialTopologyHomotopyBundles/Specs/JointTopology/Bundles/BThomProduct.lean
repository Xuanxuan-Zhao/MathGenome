import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BLocalEZ
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFreeSplit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C2_1

noncomputable section
open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation
open P202Specs.SingularChains (Simplex)
open P202Specs.AlexanderWhitney
open P202Specs.ThomClass (modelPair)
open Top03Specs.LocalSingular (postcompose)
open JointTopology.LocalSystems
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JointTopology.ThomProductSpec
open Bundles.BFreeSplit ThomSpec BundleOrientationSpec BOrientationSpec LinearSignSpec
universe u v w
abbrev point (r : ℕ) := (single _ (.down ℤ) (r : ℤ)).obj integers.{w}
abbrev Split (r : ℕ) := HomotopyEquiv (point.{w} r) (fiberChains.{w} r)
abbrev Y (r : ℕ) := (modelPair.{w} r).space
abbrev A (r : ℕ) : Set (Y.{w} r) := (modelPair r).subspace
variable {r : ℕ}

/-- Coordinates in the orientation line use the generator carried by e.hom.
The integral functional e.inv is its dual. -/
def weight (e : Split.{w} r) (t : Simplex (Y.{w} r) r) : ℤ :=
  ((singleObjXSelf (.down ℤ) (r : ℤ) integers).hom
    (e.inv.f r ((coords (modelPair r) r).symm
      (Submodule.Quotient.mk (Finsupp.single t 1))))).down

variable {X : TopCat.{w}} {R : Type u} [CommRing R] (L : System.{u,v} R X)
abbrev base (X : TopCat.{w}) : P202Specs.RelativeSingularChains.Pair := ⟨X,∅⟩
abbrev prod (X : TopCat.{w}) (r : ℕ) := BLocalEZ.prodPair (X := X) (A.{w} r)
abbrev pulled (r : ℕ) := BLocalEZ.coeff L (Y.{w} r)

def right (e : Split.{w} r) (q : ℕ) (a : Cochain L q) :
    Cochain (pulled L r) (q+r) := fun s =>
  (weight e (interval (postcompose (secondProjection X (Y r)) s) q r le_rfl) : R) •
    CupCapSpec.readFace a (intervalInclusion 0 q (q+r) (by omega))
      (postcompose (firstProjection X (Y r)) s)

def productType : Prop :=
  ∀ (r : ℕ) (e : Split.{w} r) (R : Type u) [CommRing R] (X : TopCat.{w})
    (L : System.{u,v} R X) (q : ℕ),
    ∃ E : localH R (base X) L q ≃ₗ[R] localH R (prod X r) (pulled L r) (q+r),
      ∀ a : cycles R (base X) L q, ∃ b : cycles R (prod X r) (pulled L r) (q+r),
        b.val.val = right L e q a.val.val ∧
        E (Submodule.Quotient.mk a) = Submodule.Quotient.mk b

def vanishingType : Prop :=
  ∀ (r : ℕ) (R : Type u) [CommRing R] (X : TopCat.{w}) (L : System.{u,v} R X)
    (n : ℕ), n < r → Subsingleton (localH R (prod X r) (pulled L r) n)

/-- The degree-zero input one yields the dual generator on every fiber.
In the generator coordinates on both copies of the orientation line this is identity. -/
def unitType : Prop :=
  ∀ (r : ℕ) (e : Split.{w} r) (X : TopCat.{w}),
    let L := constLine ℤ X
    ∃ a : cycles ℤ (base X) L 0, (∀ s, a.val.val s = (1 : ℤ)) ∧
      ∀ s, right L e 0 a.val.val s =
        weight e (interval (postcompose (secondProjection X (Y r)) s) 0 r le_rfl)

def overlapType : Prop :=
  ∀ {B : Type w} [TopologicalSpace B] (V : VBundle ℝ B) (O : Orientation V)
    (i j : Chart V) (x : B) (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet)
    (a b : H V x), Oriented ℤ (frame V i x hi) 1 a → IsGenerator ℤ a →
    Oriented ℤ (frame V j x hj) 1 b → IsGenerator ℤ b →
    let s := sign ((frame V i x hi).trans (frame V j x hj).symm)
    O.fiber x a = s • O.fiber x b ∧
    ∀ (f g : H V x →ₗ[ℤ] ℤ), f a = 1 → g b = 1 →
      f = s • g ∧ ∀ z, f z • O.fiber x a = O.fiber x z ∧ g z • O.fiber x b = O.fiber x z

/-- On any cycle the functional used by weight returns the homology coordinate.
Multiplying that coordinate by the chosen generator recovers the class. -/
def identityType : Prop :=
  ∀ (r : ℕ) (e : Split.{w} r),
    let C := fiberChains.{w} r
    let g := (singleObjHomologySelfIso (.down ℤ) (r : ℤ) integers.{w}).inv ≫
      homologyMap e.hom (r : ℤ)
    IsIso g ∧ ∀ z : C.cycles r,
      ((singleObjXSelf (.down ℤ) (r : ℤ) integers).hom
        (e.inv.f r (C.iCycles r z))).down • g (ULift.up 1) = C.homologyπ r z
end JointTopology.ThomProductSpec
