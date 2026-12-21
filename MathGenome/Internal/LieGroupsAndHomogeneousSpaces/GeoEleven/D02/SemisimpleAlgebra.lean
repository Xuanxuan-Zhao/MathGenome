import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.SemisimpleAlgebra
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.KillingCriterion
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.InnerDerivations

universe u v

namespace GeoEleven.D02.SemisimpleAlgebra

variable (k : Type u) (L : Type v) [Field k] [CharZero k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

theorem semisimple_iff_killingForm_nondegenerate :
    LieAlgebra.radical k L = ⊥ ↔ (killingForm k L).Nondegenerate :=
  LieAlgebrasAndRepresentations.semisimple_iff_killingForm_nondegenerate k L

theorem semisimple_center_eq_bot (h : LieAlgebra.radical k L = ⊥) :
    LieAlgebra.center k L = ⊥ :=
  LieAlgebrasAndRepresentations.semisimple_center_eq_bot k L h

omit [CharZero k] [FiniteDimensional k L] in
/-- Invariance identifies the orthogonal complement of the derived ideal
with the center when the Killing form is nondegenerate. -/
private theorem derived_killingCompl_eq_center (nondeg : (killingForm k L).Nondegenerate) :
    (⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆).killingCompl = LieAlgebra.center k L := by
  let J : LieIdeal k L := ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆
  change J.killingCompl = LieAlgebra.center k L
  ext x
  constructor
  · intro hx
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    apply nondeg.1
    intro z
    calc
      killingForm k L ⁅y, x⁆ z = killingForm k L z ⁅y, x⁆ :=
        LieModule.traceForm_comm k L L _ _
      _ = killingForm k L ⁅z, y⁆ x :=
        (LieModule.traceForm_apply_lie_apply k L L z y x).symm
      _ = 0 := J.mem_killingCompl.mp hx _ <|
        LieSubmodule.lie_mem_lie (LieSubmodule.mem_top z) (LieSubmodule.mem_top y)
  · intro hx
    apply J.mem_killingCompl.mpr
    have hker : J ≤ LieIdeal.killingCompl k L (LieAlgebra.center k L) := by
      exact (LieSubmodule.lie_le_iff _ _ _).mpr fun y _ z _ ↦ by
        apply (LieIdeal.mem_killingCompl k L _).mpr
        intro w hw
        rw [← LieModule.traceForm_apply_lie_apply k L L, ← lie_skew w y, hw y,
          neg_zero, map_zero, LinearMap.zero_apply]
    intro y hy
    exact (LieModule.traceForm_comm k L L y x).trans
      ((LieIdeal.mem_killingCompl k L _).mp (hker hy) x hx)

theorem semisimple_perfect (h : LieAlgebra.radical k L = ⊥) :
    ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤ := by
  let J : LieIdeal k L := ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆
  change J = ⊤
  have : LieAlgebra.HasTrivialRadical k L := ⟨h⟩
  have hcompl : IsCompl J J.killingCompl := J.isCompl_killingCompl
  have hbot : J.killingCompl = ⊥ :=
    (derived_killingCompl_eq_center k L
      ((semisimple_iff_killingForm_nondegenerate k L).mp h)).trans
        (semisimple_center_eq_bot k L h)
  simpa only [hbot, sup_bot_eq] using hcompl.sup_eq_top

theorem derivation_inner_unique (h : LieAlgebra.radical k L = ⊥) (D : LieDerivation k L L) :
    ∃! x : L, LieDerivation.ad k L x = D :=
  LieAlgebrasAndRepresentations.derivation_inner_unique k L h D

end GeoEleven.D02.SemisimpleAlgebra
