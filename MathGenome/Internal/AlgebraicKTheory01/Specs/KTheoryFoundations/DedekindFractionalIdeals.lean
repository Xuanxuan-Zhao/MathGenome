import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

open scoped nonZeroDivisors TensorProduct

namespace Specs.KTheoryFoundations.DedekindFractionalIdeals

universe u v

def mul_inv_cancel : Prop :=
  ∀ (R : Type u) (F : Type v) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (I : FractionalIdeal R⁰ F), I ≠ 0 → I * I⁻¹ = 1

def finite_projective : Prop :=
  ∀ (R : Type u) (F : Type v) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (I : FractionalIdeal R⁰ F), I ≠ 0 →
    Module.Finite R (I : Submodule R F) ∧ Module.Projective R (I : Submodule R F)

def tensor_mul : Prop :=
  ∀ (R : Type u) (F : Type v) [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    (I J : FractionalIdeal R⁰ F), I ≠ 0 → J ≠ 0 →
    ∃ e : ((I : Submodule R F) ⊗[R] (J : Submodule R F)) ≃ₗ[R]
        ((I * J : FractionalIdeal R⁰ F) : Submodule R F),
      ∀ (x : (I : Submodule R F)) (y : (J : Submodule R F)),
        (e (x ⊗ₜ[R] y) : F) = (x : F) * (y : F)

end Specs.KTheoryFoundations.DedekindFractionalIdeals
