import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper

namespace YeChenII.EnExpansionSpec

open ClHyperSpec (Hyperbolic)
open DiskSpec (S sphereSphericalDeriv)
open DynSpec (juliaSet)
open RatdefsSpec (Rat ratTopology ratIterate)

/-- Proposition 18.2. Hyperbolicity is open in the full degree space, and each
hyperbolic map has a uniform exponential lower bound on its Julia set. -/
def hyperbolic_open_and_expanding_type : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    @IsOpen (Rat d) (ratTopology d) {f | Hyperbolic f} ∧
    ∀ f : Rat d, Hyperbolic f →
      ∃ C Λ : ℝ, 0 < C ∧ 1 < Λ ∧
        ∀ (n : ℕ) (z : S), z ∈ juliaSet f →
          C * Λ ^ n ≤ sphereSphericalDeriv (ratIterate f n) z

end YeChenII.EnExpansionSpec
