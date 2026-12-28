import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SatisfactionFormula

namespace JointFoundations.FND02

/-- Depth approximation with arguments ω, zero, domain, relation, predicate,
depth and table. The Boolean selects the language with a unary predicate. -/
abbrev truthTable := @Core.Truth.table

/-- Set satisfaction for the syntax programs supplied by internalCodes. -/
abbrev sat := @Core.Truth.sat

/-- Set satisfaction with a unary predicate after the binary relation. -/
abbrev satUnary := @Core.Truth.satUnary

/-- Elementary inclusion, taking the smaller domain and relation first. -/
abbrev elementary := @Core.Truth.elementary

/-- Elementary inclusion with a unary predicate for each structure. -/
abbrev elementaryUnary := @Core.Truth.elementaryUnary

end JointFoundations.FND02
