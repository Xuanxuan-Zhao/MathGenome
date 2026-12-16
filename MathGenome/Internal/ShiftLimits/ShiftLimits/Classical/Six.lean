import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Six
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SixConditions

namespace ShiftLimits.Classical

open OrdinaryV89

universe v

/-- The six conditions of Theorem 1.1, with the very short interval argument
providing the implication from prime distance to logarithmic windows. -/
theorem sixConditions : SixSpec.sixConditionsStatement.{v} := by
  intro b hb hmul
  obtain ⟨hDU, hDC, hDO, hDM, hDE, _⟩ :=
    OrdinaryV89.SixConditions.sixConditions.{v} b hb hmul
  exact ⟨hDU, ⟨ShortContradiction.primeImpliesLogarithmic b hb hmul, hDC.mpr⟩,
    hDO, hDM, hDE⟩

/-- The cycle through mixed correlations and local norms uses the ordinary
implications and the dyadic subdivision of logarithmic windows. -/
theorem ordinaryCycle : SixSpec.ordinaryCycleStatement := by
  intro b hb hmul
  obtain ⟨_, _, hEU, hEC, _⟩ := OrdinaryV89.OrdinaryCycle.ordinaryCycle.{0} b hb hmul
  exact ⟨hEC.mpr, hEU.mp, DyadicWindows.ordinaryImpliesLogarithmic b hb⟩

theorem zeroConditions : SixSpec.zeroConditionsStatement.{v} := by
  intro b hb
  obtain ⟨hD, hU, hC, hO, hM, hE, _⟩ := OrdinaryV89.SixConditions.zeroConditions.{v} b hb
  exact ⟨hD, hU, hC, hO, hM, hE⟩

theorem affineProductOfZeroFactor : SixSpec.affineProductOfZeroFactorStatement := by
  classical
  intro k L f i hi n
  unfold affineProduct
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zeroExtend_of_zeroOnPositive (f i) hi _)

end ShiftLimits.Classical
