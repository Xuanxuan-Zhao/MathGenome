import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Noetherian.Basic

namespace JointGeometry.Specs

universe u v

/-- A power of an ideal vanishing on the nonnormal locus sends the
normalization back into the base ring by multiplication. -/
def conductorPowerType : Prop :=
  ∀ (A : Type u) (K : Type v) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Module.Finite A (integralClosure A K)]
    (J : Ideal A),
    (∀ (p : Ideal A) [p.IsPrime], ¬ IsIntegrallyClosed (Localization.AtPrime p) → J ≤ p) →
    ∃ n : ℕ, ∀ x ∈ J ^ n, ∀ y : integralClosure A K,
      ∃ z : A, algebraMap A K z = algebraMap A K x * (y : K)

end JointGeometry.Specs
