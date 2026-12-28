import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactIdeal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.AtkinsonParametrices
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.LeftBanachParametrices
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.RightBanachParametrices

namespace FourVolumeAnalysis.AN09.C02_03
universe u v w

open ExpandedFA.Fredholm

private theorem complemented {𝕜 : Type u} [RCLike 𝕜] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (M : Submodule 𝕜 H) (h : IsClosed (M : Set H)) : M.ClosedComplemented := by
  letI : CompleteSpace M := h.completeSpace_coe
  exact ⟨M.orthogonalProjectionOnto, M.orthogonalProjectionOnto_mem_subspace_eq_self⟩

theorem atkinson_compact
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    C02_02.IsFredholm T ↔
      ∃ S : Y →L[𝕜] X, IsCompactOperator (S.comp T - ContinuousLinearMap.id 𝕜 X) ∧
        IsCompactOperator (T.comp S - ContinuousLinearMap.id 𝕜 Y) := by
  refine (atkinson_compact_parametrix T).trans (exists_congr fun S => ?_)
  exact and_congr (compact_iff_unitBall (S.comp T - ContinuousLinearMap.id 𝕜 X)).symm
    (compact_iff_unitBall (T.comp S - ContinuousLinearMap.id 𝕜 Y)).symm

theorem atkinson_finite_rank
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    C02_02.IsFredholm T ↔
      ∃ S : Y →L[𝕜] X, FiniteDimensional 𝕜 (S.comp T - ContinuousLinearMap.id 𝕜 X).range ∧
        FiniteDimensional 𝕜 (T.comp S - ContinuousLinearMap.id 𝕜 Y).range := by
  exact atkinson_finite_rank_parametrix T

theorem left_test
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    ∀ S : Y →L[𝕜] X, IsCompactOperator (S.comp T - ContinuousLinearMap.id 𝕜 X) →
      IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 T.ker := by
  intro S h
  obtain ⟨hc, _, hf⟩ := (left_banach_parametrices T).1.mpr
    ⟨S, (S.comp T - ContinuousLinearMap.id 𝕜 X),
      (compact_iff_unitBall _).mp h, (add_sub_cancel _ _).symm⟩
  exact ⟨hc, hf⟩

theorem left_converse
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 X] [InnerProductSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 T.ker →
      ∃ S : Y →L[𝕜] X, IsCompactOperator (S.comp T - ContinuousLinearMap.id 𝕜 X) := by
  rintro ⟨hc, hf⟩
  obtain ⟨S, K, hk, he⟩ := (left_banach_parametrices T).1.mp
    ⟨hc, complemented T.range hc, hf⟩
  refine ⟨S, ?_⟩
  rw [he, add_sub_cancel_left]
  exact (compact_iff_unitBall K).mpr hk

theorem right_test
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    ∀ S : Y →L[𝕜] X, IsCompactOperator (T.comp S - ContinuousLinearMap.id 𝕜 Y) →
      IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 (Y ⧸ T.range) := by
  intro S h
  obtain ⟨hc, hf, _⟩ := (right_banach_parametrices T).1.mpr
    ⟨S, (T.comp S - ContinuousLinearMap.id 𝕜 Y),
      (compact_iff_unitBall _).mp h, (add_sub_cancel _ _).symm⟩
  exact ⟨hc, hf⟩

theorem right_converse
    {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 X] [InnerProductSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] (T : X →L[𝕜] Y) :
    IsClosed (T.range : Set Y) ∧ FiniteDimensional 𝕜 (Y ⧸ T.range) →
      ∃ S : Y →L[𝕜] X, IsCompactOperator (T.comp S - ContinuousLinearMap.id 𝕜 Y) := by
  rintro ⟨hc, hf⟩
  obtain ⟨S, K, hk, he⟩ := (right_banach_parametrices T).1.mp
    ⟨hc, hf, complemented T.ker T.isClosed_ker⟩
  refine ⟨S, ?_⟩
  rw [he, add_sub_cancel_left]
  exact (compact_iff_unitBall K).mpr hk

end FourVolumeAnalysis.AN09.C02_03
