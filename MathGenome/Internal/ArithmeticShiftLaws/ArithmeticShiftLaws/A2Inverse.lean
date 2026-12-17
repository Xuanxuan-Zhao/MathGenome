import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.A2Inverse
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AEndpoint
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WeightedInverse

namespace ArithmeticShiftLaws.A2Inverse

open A2InverseSpec CharacterPhaseSpec
open ComplexShiftLimits.Companion

/-- The primitive inverse bound for the zero-extended mean at the original cutoff. -/
theorem weightedInverse : weightedInverseStatement := by
  intro k h d δ hk hh hδ
  obtain ⟨C, N₀, hC, hInverse⟩ := WeightedInverse.weightedInverse k h d δ hk hh hδ
  refine ⟨C, N₀, hC, ?_⟩
  intro N ψ f hN hCorr i
  rw [AEndpoint.weightedCorrelation_eq] at hCorr
  obtain ⟨χ, t, hConductor, hHeight, hDistance⟩ := hInverse N ψ f hN hCorr i
  have hPrimitive : IsPrimitiveCharacter χ.character := χ.primitive
  have hLevel : χ.character.conductor = (χ.level : ℕ) := χ.primitive
  rw [hLevel] at hConductor
  exact ⟨χ.level, χ.character, t, hPrimitive, hConductor, hHeight, hDistance⟩

/-- Estimate (I) with the circle-valued extension at nonpositive inputs. -/
theorem phaseInverse : phaseInverseStatement :=
  AEndpoint.inverseEstimate_iff.mpr WeightedInverse.weightedInverse

end ArithmeticShiftLaws.A2Inverse
