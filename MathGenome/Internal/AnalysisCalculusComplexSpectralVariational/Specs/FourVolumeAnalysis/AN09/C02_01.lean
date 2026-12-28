import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace FourVolumeAnalysis.AN09

open ContinuousLinearMap InnerProductSpace

def Specs.compact_iff_banachAdjoint : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y),
    IsCompactOperator T ↔ IsCompactOperator ((compL 𝕜 X Y 𝕜).flip T)

def Specs.compact_iff_hilbertAdjoint : Prop :=
  ∀ {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (T : H →L[𝕜] G),
    IsCompactOperator T ↔ IsCompactOperator (adjoint T)

end FourVolumeAnalysis.AN09
