import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD

noncomputable section
namespace IndexGeometry.TOP08.PD
universe u v

/- The canonical formulas are shared with independent downstream specifications. -/
abbrev capDuality : PDSpec.capDualityType.{u,v} := @PDSpec.capDuality.{u,v}
abbrev bothCaps : PDSpec.bothCapsType.{u} := @PDSpec.bothCaps.{u,v}
abbrev orientedSpace : PDSpec.orientedSpaceType.{u} := @PDSpec.orientedSpace.{u,v}
abbrev inducedBoundary : PDSpec.inducedBoundaryType.{u} := @PDSpec.inducedBoundary.{u}
abbrev orientedPair : PDSpec.orientedPairType.{u} := @PDSpec.orientedPair.{u,v}
abbrev finiteComplex : PDSpec.finiteComplexType.{u} := @PDSpec.finiteComplex.{u,v}
abbrev finitePair : PDSpec.finitePairType.{u} := @PDSpec.finitePair.{u,v}
abbrev pairDegreeOne : PDSpec.pairDegreeOneType.{u} := @PDSpec.pairDegreeOne.{u}
abbrev degreeOne : PDSpec.degreeOneType.{u} := @PDSpec.degreeOne.{u}
abbrev middleValue : PDSpec.middleValueType.{u} := @PDSpec.middleValue.{u}
abbrev middleIntersection : PDSpec.middleIntersectionType.{u,v} := @PDSpec.middleIntersection.{u,v}

end IndexGeometry.TOP08.PD
