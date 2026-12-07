import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPushforwardOnChow
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.ChowTameStalkComparison

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.DivisorSpecs

noncomputable section

attribute [local instance] specializationOrder

variable {X : Scheme.{u}}

/-- The natural restriction from the stalk at a point to a generization. -/
abbrev toGenerization (y : X) (P : Spec (X.presheaf.stalk y)) :=
  X.presheaf.stalkSpecializes (show X.fromSpecStalk y P ⤳ y by
    have h := Set.mem_range_self (f := X.fromSpecStalk y) P
    rw [Scheme.range_fromSpecStalk] at h
    exact h)

/-- The reduced closure's stalk map at a point over the specified ambient point. -/
abbrev closureStalkMap (x y : X) (z : reducedClosure x)
    (h : reducedClosureι x z = y) :=
  (X.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ (reducedClosureι x).stalkMap z

/-- Prime height agrees with codimension under the canonical map from the local spectrum. -/
def generizationHeightType : Prop :=
  ∀ {X : Scheme.{u}} (y : X) (P : Spec (X.presheaf.stalk y)),
    P.asIdeal.height = Order.coheight (X.fromSpecStalk y P)

/-- Reindex the codimension-one generizations in the grading used by the cycle groups. -/
def heightOneCyclePointsType : Prop :=
  ∀ {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (r : ℤ)
    (_ : HasDimension (topologicalKrullDim X) (r + 1)) (y : CyclePoint X (r - 1)),
    ringKrullDim (X.presheaf.stalk y.val) = 2 ∧
    ∃ e : {P : Spec (X.presheaf.stalk y.val) // P.asIdeal.height = 1} ≃
      {x : CyclePoint X r // x.val ⤳ y.val},
      ∀ P, (e P).val.val = X.fromSpecStalk y.val P.val

/-- The ambient stalk is the prime localization. The isomorphism identifies
its residue map and the length order of fractions in the ambient function field. -/
def stalkLocalizationType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (y : X) (P : Spec (X.presheaf.stalk y)),
    let R := X.presheaf.stalk y
    letI : P.asIdeal.IsPrime := P.isPrime
    let x := X.fromSpecStalk y P
    ∃ (e : Localization.AtPrime P.asIdeal ≃+* X.presheaf.stalk x)
      (eκ : X.residueField x ≃+* P.asIdeal.ResidueField),
      (∀ s : R, e (algebraMap R (Localization.AtPrime P.asIdeal) s) =
        toGenerization y P s) ∧
      (∀ s : R, algebraMap (X.presheaf.stalk x) X.functionField
        (e (algebraMap R (Localization.AtPrime P.asIdeal) s)) =
          algebraMap R X.functionField s) ∧
      (∀ s, eκ (X.residue x (e s)) = IsLocalRing.residue _ s) ∧
      (P.asIdeal.height = 1 →
        ∀ (a b : Localization.AtPrime P.asIdeal) (f : X.functionFieldˣ),
          b ≠ 0 →
          f.val * algebraMap (X.presheaf.stalk x) X.functionField (e b) =
            algebraMap (X.presheaf.stalk x) X.functionField (e a) →
          Scheme.ord f.val x =
            ((Ring.ord _ a).toNat : ℤ) - ((Ring.ord _ b).toNat : ℤ))

/-- The canonical reduced closure has one point over the specialization.
Its stalk is the quotient by the local prime. The generic and residue maps
give the compatible identifications of its function field. -/
def closureComparisonType : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (y : X) (_ : Order.coheight y = 2)
    (P : Spec (X.presheaf.stalk y)) (_ : P.asIdeal.height = 1),
    let R := X.presheaf.stalk y
    letI : P.asIdeal.IsPrime := P.isPrime
    let x := X.fromSpecStalk y P
    let Z := reducedClosure x
    let i := reducedClosureι x
    (∃! z : Z, i z = y) ∧
    ∃ (hZ : IsIntegral Z),
      letI := hZ
      ∃ (hx : i (genericPoint Z) = x),
        (∀ (z : Z) (hz : i z = y), Order.coheight z = 1 ∧
          ∃ q : (R ⧸ P.asIdeal) ≃+* Z.presheaf.stalk z,
            ∀ s : R, q (Ideal.Quotient.mk _ s) = closureStalkMap x y z hz s) ∧
        ∃ (f : X.residueField x ≃+* Z.functionField)
          (g : Z.functionField ≃+* P.asIdeal.ResidueField),
          (∀ s : X.presheaf.stalk x,
            f (X.residue x s) =
              closureStalkMap x x (genericPoint Z) hx s) ∧
          (∀ s : R, g (f (X.residue x (toGenerization y P s))) =
            algebraMap R P.asIdeal.ResidueField s) ∧
          (∀ (z : Z) (hz : i z = y) (s : R),
            g (algebraMap (Z.presheaf.stalk z) Z.functionField
              (closureStalkMap x y z hz s)) = algebraMap R P.asIdeal.ResidueField s)

/-- The principal image on the reduced closure uses the length order of a
fraction in the actual quotient stalk. -/
def principalImageAtType : Prop :=
  ∀ {X : Scheme.{u}} [IsNoetherian X] (r : ℤ) (y : CyclePoint X r)
    (P : Spec (X.presheaf.stalk y.val)),
    let R := X.presheaf.stalk y.val
    let x := X.fromSpecStalk y.val P
    let Z := reducedClosure x
    let i := reducedClosureι x
    ∀ [IsIntegral Z] (z : Z) (_ : i z = y.val) (_ : Order.coheight z = 1)
      (q : (R ⧸ P.asIdeal) ≃+* Z.presheaf.stalk z),
      letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
      ∀ (w : Z.functionFieldˣ) (D : WeilDiv Z)
        (_ : ∀ t, weilCoefficient D t = Scheme.ord w.val t)
        (a b : R ⧸ P.asIdeal) (_ : b ≠ 0),
        w.val * algebraMap (Z.presheaf.stalk z) Z.functionField (q b) =
            algebraMap (Z.presheaf.stalk z) Z.functionField (q a) →
        principalImage r i D y =
          ((Ring.ord _ a).toNat : ℤ) - ((Ring.ord _ b).toNat : ℤ)

/-- A principal image has no coefficient outside the reduced closure. -/
def principalImageAwayType : Prop :=
  ∀ {X : Scheme.{u}} [IsNoetherian X] (r : ℤ) (y : CyclePoint X r) (x : X)
    (D : WeilDiv (reducedClosure x)), ¬ x ⤳ y.val →
      principalImage r (reducedClosureι x) D y = 0

end

end Specs.SchemeFoundations.ChowTameStalkComparison
