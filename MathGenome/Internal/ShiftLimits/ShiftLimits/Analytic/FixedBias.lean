import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.FixedBias
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FixedBias
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CrudePair

namespace ShiftLimits.Analytic.FixedBias

universe u v

theorem fixedBias : FixedBiasSpec.fixedBiasStatement.{u,v} := by
  intro η hη
  obtain ⟨K, hK, hModelBias⟩ := OrdinaryV89.FixedBias.modelBias.{u,v} η hη
  refine ⟨K, hK, ?_⟩
  intro N k dim M B F hF
  obtain ⟨X₁, H₁, hModel⟩ := hModelBias B F hF
  obtain ⟨C, A, X₂, H₂, hC, hA, hBox⟩ := OrdinaryV89.CrudePair.crudePair B F hF η hη
  refine ⟨C, A, max X₁ X₂, max H₁ H₂, hC, hA, ?_⟩
  intro X H f a hX hH hShort hf hm ha hBias
  obtain ⟨hScalar, hDistance, hCorrelation⟩ :=
    hModel X H f a ((le_max_left _ _).trans hX) ((le_max_left _ _).trans hH)
      hShort hf hm ha hBias
  exact ⟨hScalar, hDistance, hCorrelation,
    hBox X H f a ((le_max_right _ _).trans hX) ((le_max_right _ _).trans hH)
      hShort hf hm ha hBias⟩

end ShiftLimits.Analytic.FixedBias
