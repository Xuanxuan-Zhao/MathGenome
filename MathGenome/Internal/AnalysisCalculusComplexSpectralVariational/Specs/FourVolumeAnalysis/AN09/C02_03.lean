import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_02

namespace FourVolumeAnalysis.AN09.C02_03
universe u v w

def Spec.atkinson_compact : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y),
    C02_02.Spec.IsFredholmValue T ↔
      ∃ S : Y →L[𝕜] X, IsCompactOperator (S.comp T - ContinuousLinearMap.id 𝕜 X) ∧
        IsCompactOperator (T.comp S - ContinuousLinearMap.id 𝕜 Y)

def Spec.atkinson_finite_rank : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y),
    C02_02.Spec.IsFredholmValue T ↔
      ∃ S : Y →L[𝕜] X, FiniteDimensional 𝕜 (S.comp T - ContinuousLinearMap.id 𝕜 X).range ∧
        FiniteDimensional 𝕜 (T.comp S - ContinuousLinearMap.id 𝕜 Y).range

def Spec.left_test : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y),
    ∀ S : Y →L[𝕜] X, IsCompactOperator (S.comp T - ContinuousLinearMap.id 𝕜 X) →
      IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 T.ker

def Spec.left_converse : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 X] [InnerProductSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y),
    IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 T.ker →
      ∃ S : Y →L[𝕜] X, IsCompactOperator (S.comp T - ContinuousLinearMap.id 𝕜 X)

def Spec.right_test : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y),
    ∀ S : Y →L[𝕜] X, IsCompactOperator (T.comp S - ContinuousLinearMap.id 𝕜 Y) →
      IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 (Y ⧸ T.range)

def Spec.right_converse : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 X] [InnerProductSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y),
    IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 (Y ⧸ T.range) →
      ∃ S : Y →L[𝕜] X, IsCompactOperator (T.comp S - ContinuousLinearMap.id 𝕜 Y)

end FourVolumeAnalysis.AN09.C02_03
