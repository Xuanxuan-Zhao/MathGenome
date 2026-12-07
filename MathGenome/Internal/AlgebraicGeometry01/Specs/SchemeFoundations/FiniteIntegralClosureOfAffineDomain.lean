import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

namespace SchemeFoundations.Specs

universe u v w x

/-- The affine-domain finiteness theorem cited in LOC11 and CUR02, for any
finite extension of a fraction field. -/
def finiteIntegralClosureOfAffineDomainType : Prop :=
  ∀ (k : Type u) (A : Type v) (K : Type w) (L : Type x)
    [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Algebra k L] [IsScalarTower k A L] [Module.Finite K L],
    Module.Finite A (integralClosure A L) ∧
      Algebra.FiniteType k (integralClosure A L) ∧ IsDomain (integralClosure A L)

/-- The fraction-field case of affine normalization used in LOC11. -/
def finiteAffineNormalizationType : Prop :=
  ∀ (k : Type u) (A : Type v) (K : Type w)
    [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field K] [Algebra A K] [IsFractionRing A K],
    Module.Finite A (integralClosure A K)

end SchemeFoundations.Specs
