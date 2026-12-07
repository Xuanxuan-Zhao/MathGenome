import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Algebra.BigOperators.Finprod

open AlgebraicGeometry CategoryTheory

namespace SchemeFoundations.DivisorOrderSpecs

universe u v

noncomputable section

open IsLocalRing

/-- The points of the normalization over the closed point of a local domain. -/
abbrev Branches (R S : Type*) [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] :=
  (maximalIdeal R).primesOver S

/-- The order of an integral element at a branch, computed in its local ring. -/
def branchOrder {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    (q : Branches R S) (a : S) : ℤ :=
  (Ring.ord (Localization.AtPrime q.1) (algebraMap S (Localization.AtPrime q.1) a)).toNat

/-- The residue-degree weighted sum of the branch orders of a quotient. -/
def weightedOrder {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S]
    (a b : S) : ℤ :=
  ∑ᶠ q : Branches R S, (q.1.inertiaDeg R : ℤ) * (branchOrder q a - branchOrder q b)

attribute [local instance] specializationOrder

/-- The local integral closure in any finite extension of the function field is finite,
with finitely many branches above the closed point, all having DVR local rings. -/
def localIntegralClosureType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (x : X) (_ : Order.coheight x = 1)
    (L : Type v) [Field L] [Algebra X.functionField L] [Module.Finite X.functionField L],
    let R := X.presheaf.stalk x
    letI : Algebra R L := Algebra.compHom L (algebraMap R X.functionField)
    let S := integralClosure R L
    Module.Finite R S ∧ Finite (Branches R S) ∧
      ∀ q : Branches R S, IsDiscreteValuationRing (Localization.AtPrime q.1)

/-- Pulling back the scheme normalization to the spectrum of a stalk gives the
spectrum of the integral closure of that stalk in the original function field. -/
def normalizationStalkModelType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] (x : X),
    let R := X.presheaf.stalk x
    let S := CommRingCat.of (integralClosure R X.functionField)
    let ν := Specs.SchemeFoundations.IntegralSchemeNormalization.fromNormalization X
    ∃ f : Spec S ⟶ Specs.SchemeFoundations.IntegralSchemeNormalization.normalization X,
      IsPullback f (Spec.map (CommRingCat.ofHom (algebraMap R S))) ν (X.fromSpecStalk x)

/-- Lengths in the original stalk and the weighted orders on the normalization
compute the same order on its function field. -/
def normalizationOrderType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (x : X) (_ : Order.coheight x = 1),
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let R := X.presheaf.stalk x
    let S := integralClosure R X.functionField
    ∀ a b : nonZeroDivisors R,
      let f := IsLocalization.mk' X.functionField a.1 b
      let len : R → ℤ := fun c ↦ (Module.length R (R ⧸ Ideal.span {c})).toNat
      Scheme.ord f x = len a.1 - len b.1 ∧
        Scheme.ord f x = weightedOrder (R := R) (algebraMap R S a.1) (algebraMap R S b.1)

/-- For a codimension-one normal stalk, the order of the field norm of a
nonzero fraction equals the residue-degree weighted sum of its DVR orders.
The field extension need only be finite. -/
def normOrderType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (x : X) (_ : Order.coheight x = 1) [IsIntegrallyClosed (X.presheaf.stalk x)]
    (L : Type v) [Field L] [Algebra X.functionField L] [Module.Finite X.functionField L],
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    let R := X.presheaf.stalk x
    letI : Algebra R L := Algebra.compHom L (algebraMap R X.functionField)
    let S := integralClosure R L
    ∀ (a b : S), a ≠ 0 → b ≠ 0 →
      Scheme.ord (Algebra.norm X.functionField (algebraMap S L a / algebraMap S L b)) x =
        weightedOrder (R := R) a b

end

end SchemeFoundations.DivisorOrderSpecs
