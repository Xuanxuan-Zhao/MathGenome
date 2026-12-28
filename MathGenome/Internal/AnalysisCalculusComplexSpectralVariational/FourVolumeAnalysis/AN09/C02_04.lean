import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactIdeal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.IndexStability

namespace FourVolumeAnalysis.AN09.C02_04
open FourVolumeAnalysis.AN09.C02_02
open scoped Topology

theorem stability :
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    IsOpen {T : X →L[𝕜] Y | IsFredholm T} ∧
    ∀ (T : X →L[𝕜] Y) (hT : IsFredholm T),
      ∀ᶠ S in 𝓝 T, ∃ hS : IsFredholm S,
        fredholmIndex S hS = fredholmIndex T hT := by
  intro 𝕜 X Y _ _ _ _ _ _ _
  exact ⟨ExpandedFA.Fredholm.isOpen_isFredholm (𝕜 := 𝕜) (X := X) (Y := Y),
    fun T hT => ExpandedFA.Fredholm.fredholmIndex_eventually_eq T hT⟩

theorem compactPerturbation :
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T K : X →L[𝕜] Y), IsCompactOperator K →
    (IsFredholm (T + K) ↔ IsFredholm T) ∧
    ∀ hT : IsFredholm T, ∃ h : IsFredholm (T + K),
      fredholmIndex (T + K) h = fredholmIndex T hT := by
  intro 𝕜 X Y _ _ _ _ _ _ _ T K hK
  have hc : ExpandedFA.Compactness.IsCompactLinearMap K.toLinearMap :=
    (compact_iff_unitBall K).mp hK
  have he := ExpandedFA.Fredholm.isFredholm_add_compact_iff T K hc
  refine ⟨he, fun hT => ?_⟩
  have h := he.mpr hT
  exact ⟨h, ExpandedFA.Fredholm.fredholmIndex_add_compact T K hc hT h⟩

theorem additivity :
  ∀ {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (T : X →L[𝕜] Y) (U : Y →L[𝕜] Z)
    (hT : IsFredholm T) (hU : IsFredholm U),
    ∃ h : IsFredholm (U.comp T),
      fredholmIndex (U.comp T) h = fredholmIndex U hU + fredholmIndex T hT := by
  intro 𝕜 X Y Z _ _ _ _ _ _ _ _ _ _ T U hT hU
  have h := ExpandedFA.Fredholm.isFredholm_comp T U hT hU
  exact ⟨h, ExpandedFA.Fredholm.fredholmIndex_comp T U hT hU h⟩

end FourVolumeAnalysis.AN09.C02_04
