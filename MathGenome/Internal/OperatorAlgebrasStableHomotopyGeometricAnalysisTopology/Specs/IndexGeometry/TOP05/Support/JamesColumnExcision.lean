import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnGeometry

open CategoryTheory HomologicalComplex
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative

def sliceEquivSpec : Prop :=
  ∀ (n k : ℕ), 0 < n → 0 < k → k ≤ n →
    ∀ (G : Type) [AddCommGroup G] (j : ℕ),
    ∃ e : relative n k G j ≃+ (∀ b : Shape n k, modelH b G (deg n j)),
      ∀ x b, e x b = homologyMap ((OrdinarySpec.contra G).map (slice b).op) (deg n j) x

end IndexGeometry.TOP05.JamesBonds.Charts.Relative
