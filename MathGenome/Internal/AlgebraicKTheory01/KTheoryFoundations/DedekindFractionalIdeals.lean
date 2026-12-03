import Mathlib.RingTheory.PicardGroup
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DedekindFractionalIdeals

open scoped nonZeroDivisors TensorProduct

namespace KTheoryFoundations.DedekindFractionalIdeals

variable {R F : Type*} [CommRing R] [IsDedekindDomain R]
  [Field F] [Algebra R F] [IsFractionRing R F]

theorem mul_inv_cancel (I : FractionalIdeal R⁰ F) (hI : I ≠ 0) : I * I⁻¹ = 1 :=
  (isDedekindDomain_iff_mul_inv_cancel (A := R) (K := F)).mp inferInstance I hI

private noncomputable def submoduleUnit (I : FractionalIdeal R⁰ F) (hI : I ≠ 0) :
    (Submodule R F)ˣ :=
  Units.map (FractionalIdeal.coeSubmoduleHom R⁰ F).toMonoidHom
    ⟨I, I⁻¹, mul_inv_cancel I hI, by rw [mul_comm, mul_inv_cancel I hI]⟩

theorem finite_projective (I : FractionalIdeal R⁰ F) (hI : I ≠ 0) :
    Module.Finite R (I : Submodule R F) ∧ Module.Projective R (I : Submodule R F) :=
  ⟨Module.Finite.iff_fg.mpr (I.fg_of_isNoetherianRing le_rfl),
    Submodule.projective_of_isUnit ⟨submoduleUnit I hI, rfl⟩⟩

theorem tensor_mul (I J : FractionalIdeal R⁰ F) (hI : I ≠ 0) (hJ : J ≠ 0) :
    ∃ e : ((I : Submodule R F) ⊗[R] (J : Submodule R F)) ≃ₗ[R]
        ((I * J : FractionalIdeal R⁰ F) : Submodule R F),
      ∀ (x : (I : Submodule R F)) (y : (J : Submodule R F)),
        (e (x ⊗ₜ[R] y) : F) = (x : F) * (y : F) := by
  refine ⟨Submodule.tensorEquivMul (submoduleUnit I hI) (submoduleUnit J hJ) ≪≫ₗ
    LinearEquiv.ofEq _ _ (FractionalIdeal.coe_mul I J).symm, ?_⟩
  intro x y
  rfl

end KTheoryFoundations.DedekindFractionalIdeals
