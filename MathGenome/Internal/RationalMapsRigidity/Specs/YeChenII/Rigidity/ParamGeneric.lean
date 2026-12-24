import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper
import Mathlib.Topology.GDelta.Basic

noncomputable section

namespace YeChenII.ParamGenericSpec

open RatdefsSpec (Rat ratTopology)
open ClHyperSpec (Generic)

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

/-- For every degree at least two, the simple-critical maps with pairwise distinct
critical orbit points indexed by critical point and time form a dense Gδ set. -/
def generic_dense_gdelta_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    Dense {f : Rat d | Generic f} ∧ IsGδ {f : Rat d | Generic f}

end YeChenII.ParamGenericSpec
