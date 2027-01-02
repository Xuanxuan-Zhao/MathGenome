import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationModels

namespace IndexGeometry.TOP05.PermutationSmashSpec
open PermutationSpec
universe u

def existsCofibrant : Prop :=
  ∀ A B : SimSpec.{u}, cofibrant A → cofibrant B →
    ∃ (C : SimSpec.{u}) (p : ProductMap A B C), universalPair p ∧ cofibrant C

end IndexGeometry.TOP05.PermutationSmashSpec
