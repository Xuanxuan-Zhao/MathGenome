import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClProjective
import Mathlib.Topology.Baire.LocallyCompactRegular

noncomputable section

namespace YeChenII.ParamsSpec

open ClParamdefsSpec ClProjectiveSpec RatdefsSpec

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

/-- The coefficient homeomorphism uses the canonical evaluation of a homogeneous pair,
with uniform spherical convergence on the space of rational maps. -/
def rat_coefficient_homeomorph_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d), ∃ e : rationalCoefficientLocus d ≃ₜ Rat d,
    ∀ p : rationalCoefficientLocus d,
      e p = representedRat (by omega) ⟨(pairCoefficients d).symm p.val.rep, p.property⟩

/-- Each normalized coefficient chart is an open chart in complex dimension (2d+1).
The transition maps for these coordinates are supplied by the projective charts. -/
def rat_coefficient_charts_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d),
    (∀ i : CoefficientIndex d, IsOpen (rationalChartDomain i)) ∧
    (∀ i : CoefficientIndex d,
      Topology.IsOpenEmbedding (ratInCoefficientChart (by omega : 1 ≤ d) i)) ∧
    (∀ f : Rat d, ∃ (i : CoefficientIndex d) (t : rationalChartDomain i),
      ratInCoefficientChart (by omega : 1 ≤ d) i t = f)

def rat_parameter_properties_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    IsConnected (Set.univ : Set (Rat d)) ∧ LocallyCompactSpace (Rat d) ∧ BaireSpace (Rat d)

end YeChenII.ParamsSpec
