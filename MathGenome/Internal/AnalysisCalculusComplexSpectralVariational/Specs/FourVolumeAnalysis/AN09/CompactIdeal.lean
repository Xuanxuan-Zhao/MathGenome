import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace FourVolumeAnalysis.AN09

def Specs.compact_iff_unitBall : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    ∀ T : X →L[𝕜] Y, IsCompactOperator T ↔
      IsCompact (closure (T '' Metric.closedBall 0 1))

def Specs.compact_subspace : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y],
    IsCompactOperator (0 : X →L[𝕜] Y) ∧
    ∀ T S : X →L[𝕜] Y, IsCompactOperator T → IsCompactOperator S →
      IsCompactOperator (T + S) ∧ ∀ c : 𝕜, IsCompactOperator (c • T)

def Specs.compact_closed : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
    IsClosed {T : X →L[𝕜] Y | IsCompactOperator T}

def Specs.compact_compositions : Prop :=
  ∀ {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z],
    ∀ (T : X →L[𝕜] Y) (S : Y →L[𝕜] Z),
      (IsCompactOperator T → IsCompactOperator (S.comp T)) ∧
      (IsCompactOperator S → IsCompactOperator (S.comp T))

def Specs.compact_approximation : Prop :=
  ∀ {𝕜 X H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H],
    ∀ T : X →L[𝕜] H, IsCompactOperator T →
      T ∈ closure {S : X →L[𝕜] H | FiniteDimensional 𝕜 (LinearMap.range S.toLinearMap)}

end FourVolumeAnalysis.AN09
