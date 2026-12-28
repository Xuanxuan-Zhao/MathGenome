import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Fredholm.Definitions

noncomputable section
namespace FourVolumeAnalysis.AN09.C02_02.Spec
universe u v w

def IsFredholmType :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y],
    (X →L[𝕜] Y) → Prop

def IsFredholmValue : IsFredholmType :=
  fun {_} _ {_} {_} _ _ _ _ _ _ T =>
    ExpandedFA.Fredholm.DefinitionsSpec.IsFredholmValue T

def fredholmIndexType :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y), IsFredholmValue T → ℤ

def fredholmIndexValue : fredholmIndexType :=
  fun {_} _ {_} {_} _ _ _ _ _ _ T h =>
    ExpandedFA.Fredholm.DefinitionsSpec.fredholmIndexValue T h

end FourVolumeAnalysis.AN09.C02_02.Spec
