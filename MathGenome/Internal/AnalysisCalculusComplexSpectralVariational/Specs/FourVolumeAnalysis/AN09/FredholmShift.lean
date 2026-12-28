import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_02
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace FourVolumeAnalysis.AN09.FredholmShift.Spec
open FourVolumeAnalysis.AN09.C02_02.Spec

def indexZero : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (K : X →L[𝕜] X), IsCompactOperator K →
    ∀ a : 𝕜, a ≠ 0 →
      ∃ h : IsFredholmValue (a • (1 : X →L[𝕜] X) - K),
        fredholmIndexValue (a • (1 : X →L[𝕜] X) - K) h = 0

def invertibility : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (K : X →L[𝕜] X), IsCompactOperator K →
    ∀ a : 𝕜, a ≠ 0 →
      let T := a • (1 : X →L[𝕜] X) - K
      (IsUnit T ↔ T.ker = ⊥) ∧ (IsUnit T ↔ Function.Injective T) ∧
        (IsUnit T ↔ Function.Surjective T)

end FourVolumeAnalysis.AN09.FredholmShift.Spec
