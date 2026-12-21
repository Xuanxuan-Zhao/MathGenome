import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactKilling
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.CompactLieSplit
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.SemisimpleAlgebra
import Mathlib.Analysis.InnerProductSpace.Trace

namespace GeoEleven.C05.CompactKilling

open LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [Module.Finite ℝ L]

local notation "D" => derivedSeries ℝ L 1

/-- The intrinsic Killing form on the derived ideal is negative definite. -/
theorem derived_killingForm_neg (B : LinearMap.BilinForm ℝ L) (hSymm : B.IsSymm)
    (hPos : ∀ x : L, x ≠ 0 → 0 < B x x) (hInv : B.lieInvariant L)
    (x : D) (hx : x ≠ 0) : killingForm ℝ D x x < 0 := by
  classical
  have hNonneg (y : D) : 0 ≤ B (y : L) (y : L) := by
    by_cases hy : (y : L) = 0
    · simp [hy]
    · exact (hPos _ hy).le
  let core : InnerProductSpace.Core ℝ D :=
    { inner := fun y z => B (y : L) (z : L)
      conj_inner_symm := fun y z => hSymm.eq _ _
      re_inner_nonneg := hNonneg
      add_left := fun y z w => by
        change B ((y : L) + (z : L)) (w : L) = _
        rw [map_add, LinearMap.add_apply]
      smul_left := fun y z r => by
        change B (r • (y : L)) (z : L) = r * B (y : L) (z : L)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun y hy => by
        apply Subtype.ext
        by_contra h
        exact (hPos (y : L) h).ne' hy }
  let : InnerProductSpace.Core ℝ D := core
  let : NormedAddCommGroup D := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ D := InnerProductSpace.ofCore inferInstance
  let e := stdOrthonormalBasis ℝ D
  let A := ad ℝ D x
  -- Skew-adjointness turns the trace into the negative squared Hilbert–Schmidt norm.
  have hTrace : killingForm ℝ D x x = -∑ i, B (A (e i) : L) (A (e i) : L) := by
    rw [killingForm_apply_apply, LinearMap.trace_eq_sum_inner _ e, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change B (e i : L) (A (A (e i)) : L) = -B (A (e i) : L) (A (e i) : L)
    have h := congrArg Neg.neg (hInv (x : L) (e i : L) (A (e i) : L))
    rw [neg_neg] at h
    exact h.symm
  have hBasis : ∃ i, A (e i) ≠ 0 := by
    by_contra! h
    have hA : A = 0 := e.toBasis.ext (by simpa only [OrthonormalBasis.coe_toBasis,
      LinearMap.zero_apply] using h)
    have hCentral : x ∈ center ℝ D := by
      apply (LieModule.mem_maxTrivSubmodule ℝ D D x).mpr
      intro y
      have hxy : ⁅x, y⁆ = 0 := LinearMap.congr_fun hA y
      exact (lie_skew y x).symm.trans (by rw [hxy, neg_zero])
    rw [CompactLieSplit.derivedCenterEqBot B hSymm hPos hInv] at hCentral
    exact hx ((LieSubmodule.mem_bot x).mp hCentral)
  obtain ⟨i, hi⟩ := hBasis
  rw [hTrace, neg_lt_zero]
  exact Finset.sum_pos' (fun j _ => hNonneg (A (e j)))
    ⟨i, Finset.mem_univ _, hPos _ (fun h => hi (Subtype.ext h))⟩

/-- The real derived ideal has zero solvable radical. -/
theorem derived_semisimple (B : LinearMap.BilinForm ℝ L) (hSymm : B.IsSymm)
    (hPos : ∀ x : L, x ≠ 0 → 0 < B x x) (hInv : B.lieInvariant L) :
    radical ℝ D = ⊥ := by
  apply (GeoEleven.D02.SemisimpleAlgebra.semisimple_iff_killingForm_nondegenerate ℝ D).mpr
  constructor <;> intro x h <;> by_contra hx <;>
    exact (derived_killingForm_neg B hSymm hPos hInv x hx).ne (h x)

/-- The complexification of the derived ideal has zero solvable radical. -/
theorem derived_complexification_semisimple (B : LinearMap.BilinForm ℝ L) (hSymm : B.IsSymm)
    (hPos : ∀ x : L, x ≠ 0 → 0 < B x x) (hInv : B.lieInvariant L) :
    radical ℂ (Complexification D) = ⊥ :=
  LieAlgebrasAndRepresentations.semisimple_complexification D
    (derived_semisimple B hSymm hPos hInv)

end GeoEleven.C05.CompactKilling
