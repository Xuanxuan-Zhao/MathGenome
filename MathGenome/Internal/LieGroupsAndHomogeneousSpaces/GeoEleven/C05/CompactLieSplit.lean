import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.CompactLieSplit

namespace GeoEleven.C05.CompactLieSplit

open LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

local notation "D" => derivedSeries ℝ L 1
local notation "Z" => center ℝ L

theorem derivedOrthogonalEqCenter [Module.Finite ℝ L] (B : LinearMap.BilinForm ℝ L)
    (_hSymm : B.IsSymm) (hPos : ∀ x : L, x ≠ 0 → 0 < B x x) (hInv : B.lieInvariant L) :
    B.orthogonal (D).toSubmodule = (Z).toSubmodule := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LieSubmodule.mem_toSubmodule,
    LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx y
    have hBracket : ⁅y, ⁅y, x⁆⁆ ∈ (D).toSubmodule := by
      rw [LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
        derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top ⁅y, x⁆)
    have hZero := hx _ hBracket
    rw [hInv y ⁅y, x⁆ x, neg_eq_zero] at hZero
    by_contra hNonzero
    exact (ne_of_gt (hPos _ hNonzero)) hZero
  · intro hx z hz
    change z ∈ ((D : LieSubalgebra ℝ L) : Submodule ℝ L) at hz
    rw [coe_derivedSeries_one_eq] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, v, rfl⟩ := hw
      rw [hInv u v x, hx u, map_zero, neg_zero]
    | zero => simp
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | smul t a _ ha => simp [map_smul, ha]

variable [Module.Finite ℝ L]

theorem centerIsComplDerived (B : LinearMap.BilinForm ℝ L) (hSymm : B.IsSymm)
    (hPos : ∀ x : L, x ≠ 0 → 0 < B x x) (hInv : B.lieInvariant L) :
    IsCompl Z D := by
  apply LieSubmodule.isCompl_toSubmodule.mp
  rw [← derivedOrthogonalEqCenter B hSymm hPos hInv]
  apply IsCompl.symm
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hSymm.isRefl).mpr
  rw [Submodule.disjoint_def]
  intro x hx hxOrthogonal
  have hZero := LinearMap.BilinForm.mem_orthogonal_iff.mp hxOrthogonal x hx
  by_contra hNonzero
  exact (ne_of_gt (hPos x hNonzero)) hZero

theorem derivedCenterEqBot (B : LinearMap.BilinForm ℝ L) (hSymm : B.IsSymm)
    (hPos : ∀ x : L, x ≠ 0 → 0 < B x x) (hInv : B.lieInvariant L) :
    center ℝ D = ⊥ := by
  have hCompl := centerIsComplDerived B hSymm hPos hInv
  apply le_antisymm ?_ bot_le
  intro x hx
  apply (LieSubmodule.mem_bot x).mpr
  have hCentral : (x : L) ∈ Z := by
    apply (LieModule.mem_maxTrivSubmodule ℝ L L x).mpr
    intro y
    have hy : y ∈ Z ⊔ D := hCompl.sup_eq_top ▸ LieSubmodule.mem_top y
    obtain ⟨z, hz, w, hw, rfl⟩ := (LieSubmodule.mem_sup Z D y).mp hy
    have hzLie : ⁅(x : L), z⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz x
    have hwLie : ⁅w, (x : L)⁆ = 0 := by
      have h := (LieModule.mem_maxTrivSubmodule ℝ D D x).mp hx ⟨w, hw⟩
      exact congrArg Subtype.val h
    rw [add_lie, ← lie_skew z (x : L), hzLie, neg_zero, hwLie, add_zero]
  have hMem : (x : L) ∈ Z ⊓ D := (LieSubmodule.mem_inf Z D x).mpr ⟨hCentral, x.property⟩
  rw [hCompl.inf_eq_bot] at hMem
  exact Subtype.ext ((LieSubmodule.mem_bot _).mp hMem)

end GeoEleven.C05.CompactLieSplit
