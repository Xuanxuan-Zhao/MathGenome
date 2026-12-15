import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFields

open MeasureTheory Set

namespace OrdinaryV89.AffineFields

open AffineFieldsSpec

noncomputable section

abbrev reference : referenceType := @AffineFieldsSpec.reference
abbrev completedSpace : completedSpaceType := @AffineFieldsSpec.completedSpace
abbrev completedReference : completedReferenceType := @AffineFieldsSpec.completedReference
abbrev dilationInvariantUnder : dilationInvariantUnderType := @AffineFieldsSpec.dilationInvariantUnder
abbrev dilationInvariant : dilationInvariantType := @AffineFieldsSpec.dilationInvariant
abbrev primeDilationInvariant : primeDilationInvariantType := @AffineFieldsSpec.primeDilationInvariant
abbrev smoothScales : smoothScalesType := AffineFieldsSpec.smoothScales
abbrev project : projectType := @AffineFieldsSpec.project
abbrev shiftAt : shiftAtType := @AffineFieldsSpec.shiftAt
abbrev testCoordinates : testCoordinatesType := @AffineFieldsSpec.testCoordinates
abbrev IsTest : isTestType := @AffineFieldsSpec.IsTest
abbrev testField : testFieldType := @AffineFieldsSpec.testField
abbrev projectedReading : projectedReadingType := @AffineFieldsSpec.projectedReading
abbrev shiftedProjectedReading : shiftedProjectedReadingType :=
  @AffineFieldsSpec.shiftedProjectedReading

variable {k : ℕ} {v : AffineRecords.Factors k} (A : AffineModelSpec.Model v)

theorem dilationInvariantUnder_le_completedSpace (scales : Set ℕ+) :
    dilationInvariantUnder A scales ≤ completedSpace A :=
  fun _ hs => hs.1

theorem testField_le_completedSpace : testField A ≤ completedSpace A := by
  apply MeasurableSpace.generateFrom_le
  rintro s (hnull | ⟨F, _, B, hB, rfl⟩)
  · exact NullMeasurableSet.of_null hnull
  · exact dilationInvariantUnder_le_completedSpace A univ _
      (stronglyMeasurable_condExp.measurable hB)

@[simp] theorem one_mem_smoothScales (J : Finset Nat.Primes) :
    1 ∈ smoothScales J := by
  intro p hp
  exact (p.property.ne_one (Nat.dvd_one.mp hp)).elim

end
end OrdinaryV89.AffineFields
