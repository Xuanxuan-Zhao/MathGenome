import MathGenome.Internal.AdvancedCommutativeAlgebra.Specs.AdvCommAlg.Normality.TotalQuotientProduct
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.CharP.Frobenius

open IsLocalRing AdvCommAlg.Normality
universe u v w

namespace Specs.GeoVolumeTwo.FiniteComplete

def domain : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsDomain A]
    [IsAdicComplete (maximalIdeal A) A],
    ringChar (ResidueField A) = ringChar A →
    (∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p],
      (frobenius (ResidueField A) p).Finite) →
    ∀ (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
      (L : Type w) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
      [Module.Finite K L], Module.Finite A (integralClosure A L)

def reduced : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsReduced A]
    [IsAdicComplete (maximalIdeal A) A],
    ringChar (ResidueField A) = ringChar A →
    (∀ (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p],
      (frobenius (ResidueField A) p).Finite) →
    Module.Finite A (integralClosure A (FractionRing A)) ∧
    ∃ e : FractionRing A ≃+* (∀ p : MinimalPrime A, MinimalFraction A p),
      (∀ a p, e (algebraMap A (FractionRing A) a) p =
        algebraMap (A ⧸ p.val) (MinimalFraction A p) (Ideal.Quotient.mk p.val a)) ∧
      ∀ z, z ∈ integralClosure A (FractionRing A) ↔
        ∀ p, e z p ∈ integralClosure (A ⧸ p.val) (MinimalFraction A p)

end Specs.GeoVolumeTwo.FiniteComplete
