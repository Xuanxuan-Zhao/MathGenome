import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BanachDisk
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BaireBarrels
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C05_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.GeneralBipolar

open ExpandedFA.P1 ExpandedFA.P1.GeneralBipolar Set
open scoped Pointwise Topology

namespace JointAnalysis.AN07.D01_07

theorem compactDisk : D01_07Spec.compactDisk := BanachDisk.banachDisk

private theorem absorbs_image_ball {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : F →ₗ[𝕜] E) (hf : Continuous f) {A : Set E} (hA : IsBarrel 𝕜 A) :
    ∃ t : ℝ, 0 < t ∧ ∀ x : F, ‖x‖ ≤ 1 → f x ∈ t • A := by
  let := NormedSpace.restrictScalars ℝ 𝕜 F
  let := IsScalarTower.restrictScalars ℝ 𝕜 F
  let := C07Baire.baireSpace_of_completeMetric F
  have map_real (t : ℝ) (x : F) : f (t • x) = t • f x :=
    (f.restrictScalars ℝ).map_smul t x
  have hpre : IsBarrel 𝕜 (f ⁻¹' A) := by
    refine ⟨hA.1.preimage hf, ⟨balanced_iff_smul_mem.mpr ?_,
      hA.2.1.2.linear_preimage (f.restrictScalars ℝ)⟩, ?_⟩
    · intro a ha x hx
      rw [mem_preimage, map_smul]
      exact hA.2.1.1.smul_mem ha hx
    · intro x
      obtain ⟨t, ht, y, hy, he⟩ := hA.2.2 (f x)
      refine ⟨t, ht, t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
      rwa [mem_preimage, map_real, ← he, inv_smul_smul₀ ht.ne']
  have hF : LCS 𝕜 F := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hn := baireBarrelled 𝕜 F hF _ hpre
  have hb := (BoundedSets.bounded_iff_isVonNBounded 𝕜 _).mpr
    (NormedSpace.isVonNBounded_closedBall 𝕜 F 1)
  obtain ⟨t, ht, hs⟩ := hb _ hn
  refine ⟨t, ht, fun x hx => ?_⟩
  have hxball : x ∈ Metric.closedBall (0 : F) 1 := by simpa using hx
  obtain ⟨y, hy, rfl⟩ := hs t le_rfl hxball
  exact ⟨f y, hy, (map_real t y).symm⟩

theorem barrelBornivorous : D01_07Spec.barrelBornivorous := by
  intro 𝕜 E _ _ _ _ _ _ _ hE hm A hA
  refine ⟨hA.2.1, ?_⟩
  intro B hB
  let := hE.1.1
  let := hE.1.2
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let D := closure (aconv 𝕜 B)
  have hn : D.Nonempty := ⟨0, subset_closure (zero_mem_aconv B)⟩
  have hc : IsCompact D := hm _ isClosed_closure
    (C02_03.bounded_closure 𝕜 _ hE (C02_03.bounded_aconv 𝕜 B hE hB))
  have hv : Convex ℝ (aconv 𝕜 B) := by
    intro x hx y hy a b ha hb hab
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact aconv_convex (𝕜 := 𝕜) B hx hy ha hb hab
  have ha : AbsolutelyConvex 𝕜 D := ⟨(aconv_balanced B).closure, hv.closure⟩
  obtain ⟨hball, c, hi, hcomp⟩ := compactDisk 𝕜 E hE D hn hc ha
  let S := Submodule.span 𝕜 D
  let : Norm S := ⟨fun x => gauge D (x : E)⟩
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore c
  let : NormedSpace 𝕜 S := NormedSpace.ofCore c
  let : CompleteSpace S := hcomp
  obtain ⟨t, ht, hs⟩ := absorbs_image_ball S.subtype hi hA
  refine ⟨t, ht, fun x hx => ?_⟩
  have hxD : x ∈ D := subset_closure (subset_aconv B hx)
  exact hs ⟨x, Submodule.subset_span hxD⟩ ((hball _).mpr hxD)

theorem barrelledIff : D01_07Spec.barrelledIff := by
  intro 𝕜 E _ _ _ _ _ _ _ hE hm
  exact ⟨fun h A ha _ => h A ha,
    fun h A ha => h A ha (barrelBornivorous 𝕜 E hE hm A ha)⟩

end JointAnalysis.AN07.D01_07
