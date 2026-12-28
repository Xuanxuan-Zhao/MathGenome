import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C3_3

open P202Specs.CupProduct
namespace JointTopology.OrientedRings

/-- The rank-one base and the even-to-odd implication for TOP06-3.3. -/
def oddBaseAndStepType : Prop :=
  ∀ {K : Type} [CommRing K], IsUnit (2 : K) →
  ∀ (μ : NaturalCohomologyRing.{0,0} ℤ) (ν : NaturalCohomologyRing.{0,0} K),
    Odd μ ν 0 ∧ ∀ n : ℕ, Even μ ν (n+1) → Odd μ ν (n+1)

end JointTopology.OrientedRings
