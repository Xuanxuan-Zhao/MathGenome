import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidues

open scoped BigOperators

namespace OrdinaryV89.CodingRows

noncomputable section

abbrev phase : CodingRowsSpec.phaseType := @CodingRowsSpec.phase
abbrev rowIndices : CodingRowsSpec.rowIndicesType := @CodingRowsSpec.rowIndices
abbrev phaseIndices : CodingRowsSpec.phaseIndicesType := @CodingRowsSpec.phaseIndices
abbrev rowAverage : CodingRowsSpec.rowAverageType := @CodingRowsSpec.rowAverage
abbrev phaseAverage : CodingRowsSpec.phaseAverageType := @CodingRowsSpec.phaseAverage
abbrev intervalAverage : CodingRowsSpec.intervalAverageType := @CodingRowsSpec.intervalAverage
abbrev divisibilityWeight : CodingRowsSpec.divisibilityWeightType := @CodingRowsSpec.divisibilityWeight
abbrev primeWeight : CodingRowsSpec.primeWeightType := @CodingRowsSpec.primeWeight

theorem rowIndicesAtPhase (L s : ℕ) [NeZero s] (z : ProfiniteInt) :
    rowIndices L s z = phaseIndices L (phase s z) := by
  ext i
  simp only [rowIndices, phaseIndices, CodingRowsSpec.rowIndices, CodingRowsSpec.phaseIndices,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change ProfiniteInt.residue s (z + (i.val : ProfiniteInt)) = 0 ↔
    i.val % s = (-ProfiniteInt.residue s z).val
  rw [map_add, map_natCast, add_comm, add_eq_zero_iff_eq_neg, ← ZMod.val_natCast s i.val]
  exact (ZMod.val_injective s).eq_iff.symm

theorem rowAverageAtPhase (K : Type*) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
    (z : ProfiniteInt) (F : Fin L → K) :
    rowAverage K L s z F = phaseAverage K L (phase s z) F := by
  change ((s : K) / (L : K)) * (∑ i ∈ rowIndices L s z, F i) =
    ((s : K) / (L : K)) * (∑ i ∈ phaseIndices L (phase s z), F i)
  rw [rowIndicesAtPhase]

@[simp] theorem divisibilityWeightOne (K : Type*) [Semiring K] (z : ProfiniteInt) (i : ℕ) :
    divisibilityWeight K 1 z i = 1 := by
  simp [divisibilityWeight, CodingRowsSpec.divisibilityWeight, ProfiniteInt.one_divides]

end

end OrdinaryV89.CodingRows
