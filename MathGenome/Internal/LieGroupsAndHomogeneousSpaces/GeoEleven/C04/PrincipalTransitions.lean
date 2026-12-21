import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalTransitions
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.PrincipalGluing
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.SectionChanges

namespace GeoEleven

open Specs.GeoEleven.BundleGluing (includeProduct)
open Specs.GeoEleven.PrincipalTransitions

private theorem principalGluingRecoversTransitions : principalGluingRecoversTransitionsType := by
  intro B H ι EB EH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U cover g hId hComp hg
  obtain ⟨hT2, hSC, C, hM, A, hAct, hBundle, ⟨c, hBase, hInv, hTrans⟩, hs, hRecover⟩ :=
    PrincipalGluing.principalGluing cover g hId hComp hg
  refine ⟨hT2, hSC, C, hM, A, hAct, hBundle, hs, ?_, c, hBase, hInv, hTrans, ?_⟩
  · intro i j b h
    exact ⟨fun ha => (hRecover i j b h).mp ha.symm,
      fun ha => ((hRecover i j b h).mpr ha).symm⟩
  · intro i j b
    change ((c i).chart (includeProduct _ i (⟨b.val, b.property.1⟩, 1))).2⁻¹ *
      ((c i).chart (includeProduct _ j (⟨b.val, b.property.2⟩, 1))).2 = g i j b
    rw [← hInv i ⟨b.val, b.property.1⟩ 1, ← hInv j ⟨b.val, b.property.2⟩ 1,
      hTrans i i ⟨b.val, b.property.1, b.property.1⟩ 1, hTrans i j b 1]
    rw [hId i ⟨b.val, b.property.1⟩]
    simp

theorem principalTransitions : principalTransitionsType :=
  ⟨principalSectionTransitions, principalGluingRecoversTransitions,
    principalBundleSection_iff_trivial⟩

end GeoEleven
