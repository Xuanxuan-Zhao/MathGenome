import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_02
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace FourVolumeAnalysis.AN09.C02_04.Spec
open FourVolumeAnalysis.AN09.C02_02.Spec
open scoped Topology

def stability : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    IsOpen {T : X →L[𝕜] Y | IsFredholmValue T} ∧
    ∀ (T : X →L[𝕜] Y) (hT : IsFredholmValue T),
      ∀ᶠ S in 𝓝 T, ∃ hS : IsFredholmValue S,
        fredholmIndexValue S hS = fredholmIndexValue T hT

def compactPerturbation : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T K : X →L[𝕜] Y), IsCompactOperator K →
    (IsFredholmValue (T + K) ↔ IsFredholmValue T) ∧
    ∀ hT : IsFredholmValue T, ∃ h : IsFredholmValue (T + K),
      fredholmIndexValue (T + K) h = fredholmIndexValue T hT

def additivity : Prop :=
  ∀ {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (T : X →L[𝕜] Y) (U : Y →L[𝕜] Z)
    (hT : IsFredholmValue T) (hU : IsFredholmValue U),
    ∃ h : IsFredholmValue (U.comp T),
      fredholmIndexValue (U.comp T) h = fredholmIndexValue U hU + fredholmIndexValue T hT

end FourVolumeAnalysis.AN09.C02_04.Spec
