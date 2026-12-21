import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.RestrictedWeyl

/-! Normalizer, pointwise centralizer, quotient actions, and hyperplanes for D01.11. -/

noncomputable section

namespace GeoEleven.D01.RestrictedWeyl

open Specs.GeoEleven.D01.RestrictedWeyl

abbrev normalizer : NormalizerType := @normalizerValue
abbrev restriction : RestrictionType := @restrictionValue
abbrev centralizerInNormalizer : CentralizerInNormalizerType := @centralizerInNormalizerValue
abbrev centralizer : CentralizerType := @centralizerValue
abbrev WeylGroup : WeylGroupType := @WeylGroupValue
abbrev action : ActionType := @actionValue
abbrev dualAction : DualActionType := @dualActionValue
abbrev hyperplanes : HyperplanesType := @hyperplanesValue
abbrev cartanSubgroup : CartanSubgroupType := @cartanSubgroupValue
abbrev cartanAction : CartanActionType := @cartanActionValue

theorem mem_normalizer_iff : memNormalizerType := by
  intro K L _ _ _ ρ a k
  rfl

theorem restriction_apply : restrictionApplyType := by
  intro K L _ _ _ ρ a k x
  rfl

theorem mem_centralizerInNormalizer_iff : memCentralizerInNormalizerType := by
  intro K L _ _ _ ρ a k
  change restriction ρ a k = 1 ↔ ∀ x : a, ρ k (x : L) = (x : L)
  constructor
  · intro h x
    exact congrArg (fun f : a ≃ₗ[ℝ] a => (f x : L)) h
  · intro h
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext (h x)

theorem mem_centralizer_iff : memCentralizerType := by
  intro K L _ _ _ ρ a k
  change k ∈ (centralizerInNormalizer ρ a).map (normalizer ρ a).subtype ↔ _
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact (mem_centralizerInNormalizer_iff ρ a n).mp hn
  · intro h
    have hk : k ∈ normalizer ρ a := (mem_normalizer_iff ρ a k).mpr (by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
        simpa only [LinearEquiv.coe_coe, h ⟨x, hx⟩] using hx
      · intro hy
        exact Submodule.mem_map.mpr ⟨y, hy, h ⟨y, hy⟩⟩)
    exact ⟨⟨k, hk⟩, (mem_centralizerInNormalizer_iff ρ a ⟨k, hk⟩).mpr h, rfl⟩

theorem action_mk : actionMkType := by
  intro K L _ _ _ ρ a k
  rfl

theorem dualAction_apply : dualActionApplyType := by
  intro K L _ _ _ ρ a w χ x
  change χ ((action ρ a w).symm x) = χ (action ρ a w⁻¹ x)
  rw [map_inv]
  rfl

theorem cartanAction_apply : cartanActionApplyType := by
  intro G L _ _ _ _ d A k x
  rfl

end GeoEleven.D01.RestrictedWeyl
