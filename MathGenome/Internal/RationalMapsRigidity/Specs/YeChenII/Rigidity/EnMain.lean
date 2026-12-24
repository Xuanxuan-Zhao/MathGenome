import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper

noncomputable section

namespace YeChenII.EnMainSpec

open RatdefsSpec (Rat ratTopology)
open ClHyperSpec (Hyperbolic)

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

/-- Theorem 1.2. In each degree at least two, hyperbolic maps form an
open dense subset of the full rational-map space in the spherical uniform topology. -/
def hyperbolic_open_and_dense_type : Prop :=
  ∀ d : ℕ, 2 ≤ d → IsOpen {f : Rat d | Hyperbolic f} ∧ Dense {f : Rat d | Hyperbolic f}

end YeChenII.EnMainSpec
