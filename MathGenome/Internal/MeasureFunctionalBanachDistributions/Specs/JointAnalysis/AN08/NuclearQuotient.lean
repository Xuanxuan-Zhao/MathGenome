import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_03
import Mathlib.LinearAlgebra.Isomorphisms

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.NuclearQuotientSpec
open AN07.TensorTopologySpec
open _root_.Specs.JointAnalysis.AN07 _root_.Specs.JointAnalysis.AN08

/-- The completed tensor map, viewed in the ambient operator space.
Its range carries the cost norm in the last equality. -/
def identification : Prop :=
  ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y],
    let D := X →L[𝕜] 𝕜
    letI : Norm (Space true 𝕜 D Y) :=
      ⟨value true 𝕜 D Y (normSeminorm 𝕜 D) (normSeminorm 𝕜 Y)⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space true 𝕜 D Y))
      (h : topology true 𝕜 D Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 D Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      let E := Completion (Space true 𝕜 D Y)
      let j : Space true 𝕜 D Y →ₗᵢ[𝕜] E := Completion.toComplₗᵢ
      ∃ J : E →L[𝕜] (X →L[𝕜] Y),
        (∀ t : D ⊗[𝕜] Y, J (j t) = FiniteRankTensorSpec.mapValue 𝕜 X Y t) ∧
        (∀ u, J u ∈ Specs.approximable 𝕜 X Y ∧ ‖J u‖ ≤ ‖u‖) ∧
        (∀ T, T ∈ LinearMap.range J.toLinearMap ↔ IsNuclearMap T) ∧
        (∀ (T : X →L[𝕜] Y) φ y, IsNuclearRepresentation T φ y →
          ∃ u, HasSum (fun i => j (φ i ⊗ₜ[𝕜] y i)) u ∧ J u = T ∧ ‖u‖ ≤ nuclearCost φ y) ∧
        (∀ u (η : ℝ), 0 < η → ∃ φ y, IsNuclearRepresentation (J u) φ y ∧
          HasSum (fun i => j (φ i ⊗ₜ[𝕜] y i)) u ∧ nuclearCost φ y < ‖u‖ + η) ∧
        ∃ e : (E ⧸ LinearMap.ker J.toLinearMap) ≃ₗ[𝕜] LinearMap.range J.toLinearMap,
          (∀ u, (e ((LinearMap.ker J.toLinearMap).mkQ u)).val = J u) ∧
          ∀ q, ‖(e q).val‖ ≤ ‖q‖ ∧
            ∃ hn : IsNuclearMap (e q).val, nuclearNorm ⟨(e q).val, hn⟩ = ‖q‖

end JointAnalysis.AN08.NuclearQuotientSpec
