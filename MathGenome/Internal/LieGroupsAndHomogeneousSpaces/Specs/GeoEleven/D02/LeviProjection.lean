import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! The Lie algebra splitting used in D02.09. The equivalence on the
chosen subalgebra is the restriction of the canonical radical quotient. -/

universe u

namespace Specs.GeoEleven.D02.LeviProjection

def exists_levi_subalgebra_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    ∃ S : LieSubalgebra ℝ L,
      ∃ e : S ≃ₗ⁅ℝ⁆ (L ⧸ LieAlgebra.radical ℝ L),
        ∀ x : S, e x = LieSubmodule.Quotient.mk (x : L)

def levi_projection_type : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (S : LieSubalgebra ℝ L) (e : S ≃ₗ⁅ℝ⁆ (L ⧸ LieAlgebra.radical ℝ L)),
    (∀ x : S, e x = LieSubmodule.Quotient.mk (x : L)) →
    LieAlgebra.radical ℝ S = ⊥ ∧
      IsCompl S.toSubmodule (LieAlgebra.radical ℝ L).toSubmodule ∧
      ∃ p : L →ₗ⁅ℝ⁆ S,
        p.comp S.incl = LieHom.id ∧
        p.ker = LieAlgebra.radical ℝ L ∧
        ∀ x : L, e (p x) = LieSubmodule.Quotient.mk x

end Specs.GeoEleven.D02.LeviProjection
