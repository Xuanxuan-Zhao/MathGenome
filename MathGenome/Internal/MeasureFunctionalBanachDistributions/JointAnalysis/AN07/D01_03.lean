import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.NullQuotient
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.MetrizableBornological
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_01

open ExpandedFA.P1 Filter
open scoped Topology Pointwise

namespace JointAnalysis.AN07.D01_03

theorem continuous_of_bounded : D01_03Spec.forward := by
  intro 𝕜 E _ _ _ _ _ _ _ hE h F _ _ _ _ _ _ hF T hT
  let := hE.1.1
  let := hF.1.1
  let := hF.1.2
  apply continuous_of_continuousAt_zero T
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨V, hV, _, hb, hc, hsub⟩ :=
    absolutely_convex_neighborhood_basis 𝕜 F hF.2 U hU
  change T ⁻¹' U ∈ 𝓝 (0 : E)
  refine mem_of_superset (h (T ⁻¹' V) ⟨⟨?_, hc.linear_preimage (T.restrictScalars ℝ)⟩, ?_⟩)
    (Set.preimage_mono hsub)
  · intro a ha y hy
    obtain ⟨x, hx, rfl⟩ := hy
    change T (a • x) ∈ V
    rw [map_smul]
    exact hb a ha (Set.smul_mem_smul_set hx)
  · intro B hB
    obtain ⟨t, ht, hbound⟩ := hT B hB V hV
    refine ⟨t, ht, fun x hx => ?_⟩
    obtain ⟨y, hy, he⟩ := hbound t le_rfl (Set.mem_image_of_mem T hx)
    refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
    change t • y = T x at he
    change (T.restrictScalars ℝ) (t⁻¹ • x) ∈ V
    rw [map_smul]
    change t⁻¹ • T x ∈ V
    rwa [← he, inv_smul_smul₀ ht.ne']

open NullQuotient

theorem bornological_iff : D01_03Spec.characterization := by
  intro 𝕜 E _ _ _ _ _ _ _ hE
  refine ⟨continuous_of_bounded 𝕜 E hE, ?_⟩
  intro h A hA
  obtain ⟨_, ⟨p, hp⟩, hsub⟩ :=
    C02_01.algebraicGauge 𝕜 E A hA.1 (hA.absorbing hE.1)
  let : NormedSpace ℝ (V p) := NormedSpace.restrictScalars ℝ 𝕜 (V p)
  let : IsScalarTower ℝ 𝕜 (V p) := .restrictScalars _ _ _
  have hl : LCS 𝕜 (V p) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hproj : Continuous (proj p) := by
    apply h _ hl
    intro B hB
    obtain ⟨t, ht, htB⟩ := hA.2 B hB
    apply (BoundedSets.bounded_iff_isVonNBounded 𝕜 _).mpr
    apply (NormedSpace.image_isVonNBounded_iff 𝕜).mpr
    refine ⟨t, fun x hx => ?_⟩
    rw [norm_proj, hp]
    exact gauge_le_of_mem ht.le (htB hx)
  apply mem_of_superset (hproj.norm.continuousAt.preimage_mem_nhds
    (gt_mem_nhds (show ‖proj p 0‖ < (1 : ℝ) by simp)))
  intro x hx
  apply hsub
  change ‖proj p x‖ < 1 at hx
  rwa [norm_proj, hp] at hx

theorem metrizable : D01_03Spec.metrizable := metrizable_bornological

end JointAnalysis.AN07.D01_03
