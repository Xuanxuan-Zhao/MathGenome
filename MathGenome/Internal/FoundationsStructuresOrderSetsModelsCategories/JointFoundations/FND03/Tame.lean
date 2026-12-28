import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Valuation

noncomputable section
namespace JointFoundations.FND03
universe u v
abbrev valueHom : Valued.Types.valueHomType.{u,v} := @Valued.valueHom
abbrev ramificationIndex : Valued.Types.ramificationIndexType.{u,v} := @Valued.ramificationIndex
abbrev residueDegree : Valued.Types.residueDegreeType.{u,v} := @Valued.residueDegree
abbrev defect : Valued.Types.defectType.{u,v} := @Valued.defect
abbrev DegreeEquality : Valued.Types.DegreeEqualityType.{u,v} := @Valued.DegreeEquality
abbrev FiniteTameConditions : Valued.Types.FiniteTameConditionsType.{u,v} := @Valued.FiniteTameConditions
abbrev TameExtension : Valued.Types.TameExtensionType.{u,v} := @Valued.TameExtension
abbrev Tame : Valued.Types.TameType.{u} := @Valued.Tame
abbrev Defectless : Valued.Types.DefectlessType.{u} := @Valued.Defectless
abbrev AlgebraicallyMaximal : Valued.Types.AlgebraicallyMaximalType.{u} := @Valued.AlgebraicallyMaximal
abbrev ValuedFunctionField : Valued.Types.ValuedFunctionFieldType.{u,v} := @Valued.ValuedFunctionField
abbrev rationalRank : Valued.Types.rationalRankType.{u,v} := @Valued.rationalRank
abbrev NoTranscendenceDefect : Valued.Types.NoTranscendenceDefectType.{u,v} := @Valued.NoTranscendenceDefect
abbrev valuationRank : Valued.Types.valuationRankType.{u} := @Valued.valuationRank

theorem tame_defectless {K : Type u} [Field K] {V : ValuationSubring K}
    (ht : Tame V) : Defectless V := by
  intro F _ _ W i hfin
  have he := ht.2 F W i (by infer_instance)
  exact (he.2.2.1 hfin).2.2

end JointFoundations.FND03
