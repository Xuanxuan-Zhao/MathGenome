import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_FGLMDefs

/-! Shared FGLM interface for the frontier and correctness proofs. -/

namespace JointGeometry.FGLM

open Specs.GEO02.FGLMDefs

abbrev initial := @initialValue
abbrev representsQuotient := @representsQuotientValue
noncomputable abbrev Relation.polynomial := @polynomialValue
noncomputable abbrev variableMultiple := @variableMultipleValue
abbrev leastFirst := @leastFirstValue
abbrev enqueuesMultiples := @enqueuesMultiplesValue
noncomputable abbrev sourceMonomial := @sourceMonomialValue
abbrev sourceColumn := @sourceColumnValue
abbrev linearCombination := @linearCombinationValue
abbrev dependenceRelation := @dependenceRelationValue
abbrev step := @stepValue
abbrev sourceFieldOperations := @sourceFieldOperationsValue
abbrev testFieldOperations := @testFieldOperationsValue

end JointGeometry.FGLM

namespace JointGeometry.GEO02.FGLM

open Specs.GEO02.FGLMDefs

abbrev Input := @inputValue
abbrev OrderComparison := @orderComparisonValue
abbrev Accepted := @acceptedValue
abbrev Relation := @relationValue
abbrev State := @stateValue
abbrev VectorSource := @vectorSourceValue
abbrev TestOutcome := @testOutcomeValue

end JointGeometry.GEO02.FGLM
