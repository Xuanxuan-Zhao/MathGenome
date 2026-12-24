import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open D12Complex

namespace Specs.YeChenExp.FatouComponents

/-- A component through a Fatou point of a nonzero-parameter exponential map
is a proper simply connected plane domain. -/
def fatouComponent_proper_simplyConnected_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ Julia.Fatou c,
    IsDomain (Julia.fatouComponent c z) ∧
      Julia.fatouComponent c z ≠ Set.univ ∧
      SimplyConnectedSpace (Julia.fatouComponent c z)

/-- When the Fatou component of the image omits zero, the exponential map
takes the original component biholomorphically onto that component. -/
def fatouComponent_biholomorphism_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ z ∈ Julia.Fatou c,
    0 ∉ Julia.fatouComponent c (Exp.f c z) →
    IsBiholomorphism (Julia.fatouComponent c z)
      (Julia.fatouComponent c (Exp.f c z)) (Exp.f c)

end Specs.YeChenExp.FatouComponents
