import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.RingTheory.TensorProduct.Finite

open scoped nonZeroDivisors TensorProduct

namespace Specs.KTheoryFoundations.SteinitzDecomposition

universe u v w

/-- Rank is the dimension after extension of scalars to the fraction field. -/
noncomputable def genericRank (R : Type u) (F : Type v) (P : Type w)
    [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P] : ℕ :=
  Module.finrank F (F ⊗[R] P)

/-- The determinant module is the exterior power in the generic rank. -/
noncomputable abbrev determinant (R : Type u) (F : Type v) (P : Type w)
    [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P] :=
  ⋀[R]^(genericRank R F P) P

def fractionalIdeal_prod : Prop :=
  ∀ (R : Type u) (F : Type v) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (I J : FractionalIdeal R⁰ F), I ≠ 0 → J ≠ 0 →
    Nonempty (((↥(I : Submodule R F) × ↥(J : Submodule R F))) ≃ₗ[R]
      (R × ↥((I * J : FractionalIdeal R⁰ F) : Submodule R F)))

def decomposition : Prop :=
  ∀ (R : Type u) (F : Type v) (P : Type w) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P],
    0 < genericRank R F P →
    Nonempty (P ≃ₗ[R] ((Fin (genericRank R F P - 1) → R) × determinant R F P))

def rank_zero : Prop :=
  ∀ (R : Type u) (F : Type v) (P : Type w) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P],
    genericRank R F P = 0 →
      Subsingleton P ∧ Nonempty (determinant R F P ≃ₗ[R] R)

end Specs.KTheoryFoundations.SteinitzDecomposition
