import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.CompactIdeal
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Compactness.SchauderAdjoints
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace FourVolumeAnalysis.AN09

open ContinuousLinearMap InnerProductSpace

theorem compact_iff_banachAdjoint {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (T : X →L[𝕜] Y) :
    IsCompactOperator T ↔ IsCompactOperator ((compL 𝕜 X Y 𝕜).flip T) := by
  rw [compact_iff_unitBall, compact_iff_unitBall]
  exact ExpandedFA.Compactness.SchauderAdjoints.compact_iff_compact_banachTranspose 𝕜 X Y T

-- The source pairing (x,y) is Mathlib's inner y x, so the functional
-- attached to y evaluates at x as inner y x.
private theorem compact_adjoint {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (T : H →L[𝕜] G) (h : IsCompactOperator T) :
    IsCompactOperator (adjoint T) := by
  have ht := (compact_iff_banachAdjoint T).mp h
  have he : ⇑(adjoint T) = (toDual 𝕜 H).symm ∘
      ((compL 𝕜 H G 𝕜).flip T) ∘ (toDual 𝕜 G) := by
    funext y
    apply (toDual 𝕜 H).injective
    rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    ext x
    exact T.adjoint_inner_left x y
  rw [he]
  exact (ht.comp_clm (toDual 𝕜 G : G →L⋆[𝕜] StrongDual 𝕜 G)).continuous_comp
    (toDual 𝕜 H).symm.continuous

theorem compact_iff_hilbertAdjoint {𝕜 H G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
    (T : H →L[𝕜] G) :
    IsCompactOperator T ↔ IsCompactOperator (adjoint T) := by
  constructor
  · intro h
    exact compact_adjoint T h
  · intro h
    simpa only [adjoint_adjoint] using compact_adjoint (adjoint T) h

end FourVolumeAnalysis.AN09
