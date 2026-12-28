import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_3

open P202Specs.CupProduct
namespace JointTopology.OrientedRings

/-- The induction step from rank 2n+1 to rank 2n+2, including the Euler square. -/
def evenSuccessorType : Prop :=
  ∀ {K : Type} [CommRing K], IsUnit (2 : K) →
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} K)
    (n : ℕ), Odd μ ν n → Even μ ν (n+1)

end JointTopology.OrientedRings
