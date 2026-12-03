import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

open scoped DirectSum nonZeroDivisors

namespace Specs.KTheoryFoundations.DedekindTorsionFreeModules

universe u v w

/-- The finite torsion-free module assertion of SA04. -/
def directSum_fractionalIdeals : Prop :=
  ∀ (R : Type u) (F : Type v) (M : Type w)
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.IsTorsionFree R M],
    (∃ (n : ℕ) (I : Fin n → FractionalIdeal R⁰ F),
      (∀ i, I i ≠ 0) ∧ (n = 0 ↔ Subsingleton M) ∧
      Nonempty (M ≃ₗ[R] ⨁ i, (I i : Submodule R F))) ∧ Module.Projective R M

end Specs.KTheoryFoundations.DedekindTorsionFreeModules
