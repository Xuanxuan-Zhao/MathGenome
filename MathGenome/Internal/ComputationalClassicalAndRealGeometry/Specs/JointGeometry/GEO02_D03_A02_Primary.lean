import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Residual
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic

namespace Specs.JointGeometry.Primary

open Residual
attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

/-- Homogeneous primary decomposition of a proper homogeneous polynomial ideal,
including the associated primes of its quotient as a polynomial-ring module. -/
def homogeneousPrimaryDecompositionType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ} (H : Ideal (S K n)),
    H.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) →
    H ≠ ⊤ →
    ∃ s : Finset (Ideal (S K n)),
      (∀ D ∈ s, D.IsPrimary ∧
        D.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)) ∧
      s.inf id = H ∧
      (s : Set (Ideal (S K n))).Pairwise (fun D D' => D.radical ≠ D'.radical) ∧
      (∀ D ∈ s, (s.erase D).inf id ≠ H) ∧
      associatedPrimes (S K n) (S K n ⧸ H) =
        Ideal.radical '' (s : Set (Ideal (S K n)))

/-- The resulting decomposition of zero in the quotient, in the notation
used for the residual rings. -/
def quotientPrimaryDecompositionType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ} (H : Ideal (S K n)),
    H.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) →
    H ≠ ⊤ →
    ∃ s : Finset (Ideal (S K n ⧸ H)),
      IsDecomposition H s ∧
      associatedPrimes (S K n ⧸ H) (S K n ⧸ H) =
        Ideal.radical '' (s : Set (Ideal (S K n ⧸ H)))

/-- Extension and contraction through localization remove precisely the
primary components whose radicals meet the multiplicative set. -/
def localizationContractionType : Prop :=
  ∀ {R : Type u} [CommRing R] (U : Submonoid R)
    {L : Type v} [CommRing L] [Algebra R L] [IsLocalization U L]
    (s : Finset (Ideal R)), (∀ D ∈ s, D.IsPrimary) →
    haveI := Classical.propDecidable
    ((s.inf id).map (algebraMap R L)).comap (algebraMap R L) =
      (s.filter fun D => Disjoint (U : Set R) (D.radical : Set R)).inf id

/-- For a cut ideal, the preimage of the components off the hyperplane
is the saturation by the chart coordinate. -/
def saturationEqComapPType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (H : Ideal (S K n))
    (s : Finset (Ideal (S K n ⧸ H))), IsDecomposition H s →
    saturation H = (P (Ideal.Quotient.mk H (t K n)) s).comap (Ideal.Quotient.mk H)

end Specs.JointGeometry.Primary
