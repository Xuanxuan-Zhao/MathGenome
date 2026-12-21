import Mathlib.Algebra.Module.ZLattice.Basic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.DiscreteLattice

namespace GeoEleven.C02

open Module Submodule

/-- A discrete additive subgroup is generated over the integers by a real basis of its span. -/
theorem discreteLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Γ : AddSubgroup E) [DiscreteTopology Γ] :
    let W := span ℝ (Γ : Set E)
    finrank ℤ Γ.toIntSubmodule = finrank ℝ W ∧
      ∃ b : Basis (Fin (finrank ℝ W)) ℝ W,
        span ℤ (Set.range fun i => (b i : E)) = Γ.toIntSubmodule := by
  classical
  let W := span ℝ (Γ : Set E)
  change finrank ℤ Γ.toIntSubmodule = finrank ℝ W ∧
    ∃ b : Basis (Fin (finrank ℝ W)) ℝ W,
      span ℤ (Set.range fun i => (b i : E)) = Γ.toIntSubmodule
  let f := W.subtype.restrictScalars ℤ
  let L := Γ.toIntSubmodule.comap f
  have hle : Γ.toIntSubmodule ≤ W.restrictScalars ℤ := fun _ hx => subset_span hx
  have : DiscreteTopology L :=
    DiscreteTopology.preimage_of_continuous_injective (Γ : Set E)
      (continuous_subtype_val : Continuous (W.subtype : W → E)) Subtype.val_injective
  have hmap : L.map f = Γ.toIntSubmodule :=
    map_comap_eq_self (fun x hx => ⟨⟨x, hle hx⟩, rfl⟩)
  have himage : W.subtype '' (L : Set W) = (Γ : Set E) := by
    rw [show W.subtype '' (L : Set W) = (L.map f : Set E) from (map_coe f L).symm, hmap]
    rfl
  have : IsZLattice ℝ L := ⟨by
    apply map_injective_of_injective W.subtype_injective
    rw [map_span, Submodule.map_top, range_subtype, himage]⟩
  let e : L ≃ₗ[ℤ] Γ.toIntSubmodule := comapSubtypeEquivOfLe hle
  have hrank : finrank ℤ L = finrank ℝ W := ZLattice.rank ℝ L
  refine ⟨e.symm.finrank_eq.trans hrank, ?_⟩
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Free ℤ L := ZLattice.module_free ℝ L
  let b := Free.chooseBasis ℤ L
  let reindex := Fintype.equivFinOfCardEq
    ((finrank_eq_card_chooseBasisIndex (R := ℤ) (M := L)).symm.trans hrank)
  refine ⟨(b.ofZLatticeBasis ℝ).reindex reindex, ?_⟩
  rw [show Set.range (fun i => (((b.ofZLatticeBasis ℝ).reindex reindex) i : E)) =
      f '' Set.range ((b.ofZLatticeBasis ℝ).reindex reindex) from Set.range_comp f _,
    Basis.range_reindex, ← map_span f, b.ofZLatticeBasis_span ℝ, hmap]

end GeoEleven.C02
