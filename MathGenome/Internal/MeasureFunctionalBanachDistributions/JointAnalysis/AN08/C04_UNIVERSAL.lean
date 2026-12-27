import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_UNIVERSAL
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_CANTOR
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Supplements.BanachStone
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Supplements.UniversalContinuousEmbedding
import Mathlib.Analysis.Normed.Module.WeakDual

namespace JointAnalysis.AN08.Universal
open ExpandedFA.Supplements UniversalContinuousEmbedding TopologicalSpace
universe u v

theorem realClassification : Spec.realClassification.{u,v} :=
  BanachStone.real_classification

theorem complexClassification : Spec.complexClassification.{u,v} :=
  BanachStone.complex_classification

theorem converse : Spec.converse.{u,v} := BanachStone.converse

/-- Pull back along a Cantor surjection, then interpolate across the gaps. -/
private theorem intervalModel (𝕜 : Type u) [RCLike 𝕜] (K : Type v)
    [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [Nonempty K] :
    Nonempty (C(K, 𝕜) →ₗᵢ[𝕜] C(unitInterval, 𝕜)) := by
  let := metrizableSpaceMetric K
  obtain ⟨g, hg, hs⟩ := cantorImage K
  let P : C(K, 𝕜) →ₗ[𝕜] C(cantorSet, 𝕜) :=
    { toFun := fun f => f.comp ⟨g, hg⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨E, hE, hres, _⟩ := cantorExtension 𝕜
  refine ⟨{ toLinearMap := E.toLinearMap.comp P, norm_map' := ?_ }⟩
  intro f
  change ‖E (P f)‖ = ‖f‖
  apply le_antisymm
  · calc
      ‖E (P f)‖ ≤ ‖E‖ * ‖P f‖ := E.le_opNorm _
      _ = ‖P f‖ := by rw [hE, one_mul]
      _ ≤ ‖f‖ := (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun a =>
        f.norm_coe_le_norm (g a)
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro y
    obtain ⟨a, rfl⟩ := hs y
    change ‖P f a‖ ≤ _
    rw [← hres]
    exact (E (P f)).norm_coe_le_norm _

theorem banachMazur : Spec.banachMazur.{u,v} := by
  intro 𝕜 X _ _ _ _ _
  obtain ⟨hc, _, J, _⟩ := universal_evaluation_embedding 𝕜 X
  let : CompactSpace (DualUnitBall 𝕜 X) := hc
  let : Nonempty (DualUnitBall 𝕜 X) :=
    ⟨⟨0, by simp⟩⟩
  let : MetrizableSpace (DualUnitBall 𝕜 X) :=
    WeakDual.metrizable_of_isCompact 𝕜 X {f | ‖WeakDual.toStrongDual f‖ ≤ 1}
      (isCompact_iff_compactSpace.mpr hc)
  obtain ⟨T⟩ := intervalModel 𝕜 (DualUnitBall 𝕜 X)
  exact ⟨T.comp J, (T.comp J).isometry.isClosedEmbedding.isClosed_range⟩

end JointAnalysis.AN08.Universal
