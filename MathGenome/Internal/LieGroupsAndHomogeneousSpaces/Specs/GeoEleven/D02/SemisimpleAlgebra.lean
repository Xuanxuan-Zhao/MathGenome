import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.AdjointAction.Derivation

/-! The semisimple Lie algebra inputs used in the volume, including the
vanishing center used in D02.09. The characteristic-zero statements apply
over both the real and the complex numbers, including the zero algebra. -/

universe u v

namespace Specs.GeoEleven.D02.SemisimpleAlgebra

def semisimple_iff_killingForm_nondegenerate_type : Prop :=
  ∀ (k : Type u) (L : Type v) [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L],
    LieAlgebra.radical k L = ⊥ ↔ (killingForm k L).Nondegenerate

def semisimple_center_eq_bot_type : Prop :=
  ∀ (k : Type u) (L : Type v) [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L],
    LieAlgebra.radical k L = ⊥ → LieAlgebra.center k L = ⊥

def semisimple_perfect_type : Prop :=
  ∀ (k : Type u) (L : Type v) [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L],
    LieAlgebra.radical k L = ⊥ → ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤

def derivation_inner_unique_type : Prop :=
  ∀ (k : Type u) (L : Type v) [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [FiniteDimensional k L],
    LieAlgebra.radical k L = ⊥ → ∀ D : LieDerivation k L L,
      ∃! x : L, LieDerivation.ad k L x = D

end Specs.GeoEleven.D02.SemisimpleAlgebra
