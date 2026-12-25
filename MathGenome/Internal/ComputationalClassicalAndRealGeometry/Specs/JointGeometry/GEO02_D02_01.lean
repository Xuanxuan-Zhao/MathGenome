import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_01_Multipliers
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Noetherian.Basic

namespace JointGeometry.Specs

open MultiplierSpecs

universe u v

/-- The normalizer criterion for a radical ideal containing a nonzero element
and vanishing at every nonnormal prime. The scalar image of the base ring
represents it inside the identified endomorphism algebra. -/
def NormalizerCriterionStatement : Prop :=
  ∀ {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] (K : Type v)
    [Field K] [Algebra A K] [IsFractionRing A K] [Module.Finite A (integralClosure A K)]
    (J : Ideal A) (a : J), (a : A) ≠ 0 → J.IsRadical →
    (∀ (p : Ideal A) [p.IsPrime], ¬ IsIntegrallyClosed (Localization.AtPrime p) → J ≤ p) →
    (∃ e : Module.End A J ≃ₐ[A] multipliers K J,
      (∀ f : Module.End A J, (e f : K) =
        algebraMap A K (f a : A) / algebraMap A K (a : A)) ∧
      (∀ x : multipliers K J, ∀ b : J,
        algebraMap A K (e.symm x b : A) = (x : K) * algebraMap A K (b : A))) ∧
    Set.range (algebraMap A K) ⊆ (multipliers K J : Set K) ∧
    (multipliers K J : Set K) = colonFractions K J (a : A) ∧
    multipliers K J ≤ integralClosure A K ∧
    ((multipliers K J : Set K) = Set.range (algebraMap A K) ↔ IsIntegrallyClosed A)

end JointGeometry.Specs
