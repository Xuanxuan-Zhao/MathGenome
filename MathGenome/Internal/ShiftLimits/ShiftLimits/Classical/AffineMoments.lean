import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.AffineMoments
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignPatterns
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Classical.AffineMoments

open OrdinaryV89

universe v

theorem primitiveDecomposition : AffineMomentsSpec.primitiveDecompositionStatement :=
  ⟨AffineForm.primitive_decomposition, AffineForm.primitive_decomposition_unique,
    AffineForm.same_primitivePart_iff⟩

theorem contentWeightPeriodic : AffineMomentsSpec.contentWeightPeriodicStatement := by
  intro k L f
  exact ⟨OrdinaryV89.contentWeight_boundedPeriodic L f,
    fun D _ hD => OrdinaryV89.contentWeight_period L f D hD⟩

theorem removeContent : AffineMomentsSpec.removeContentStatement :=
  OrdinaryV89.remove_content

open private OrdinaryV89.SignPatterns.affineProduct_powers from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignPatterns in
theorem affineMoments : AffineMomentsSpec.affineMomentsStatement.{v} := by
  intro k L f e he
  dsimp only
  obtain ⟨hOdd, hMean⟩ := OrdinaryV89.SignPatterns.affineMoments.{v} L f e he
  simp only [OrdinaryV89.SignPatterns.affineProduct_powers L f e he] at hOdd hMean
  refine ⟨?_, hMean⟩
  intro h
  obtain ⟨⟨hOrdinary, hM⟩, hLog⟩ := hOdd h
  exact ⟨hM, fun a ha => ⟨hOrdinary a ha, hLog a ha⟩⟩

theorem squarefreeCounts : AffineMomentsSpec.squarefreeCountsStatement := by
  intro J hJ
  exact ⟨SquarefreeDensity.badResiduesCard J hJ, SquarefreeDensity.lateExclusionsBound J hJ⟩

theorem liouvilleDouble : AffineMomentsSpec.liouvilleDoubleStatement :=
  SquarefreeDensity.liouvilleDouble

theorem moebiusDouble : AffineMomentsSpec.moebiusDoubleStatement :=
  SquarefreeDensity.moebiusDouble

end ShiftLimits.Classical.AffineMoments
