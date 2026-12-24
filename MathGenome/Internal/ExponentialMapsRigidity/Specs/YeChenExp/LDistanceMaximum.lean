import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Set
open scoped ENNReal

namespace Specs.YeChenExp.LDistanceMaximum

/-- A boundary bound for the distance between two holomorphic maps into a proper
simply connected plane domain extends to the entire closed source region. -/
def hyperbolicDistance_boundary_maximum_type : Prop :=
  ∀ {D V : Set ℂ} {f g : ℂ → ℂ} {C : ℝ≥0∞},
    Bornology.IsBounded D → IsOpen V → IsSimplyConnected V → V ≠ univ →
    D12Complex.HolomorphicOn D f → D12Complex.HolomorphicOn D g →
    ContinuousOn f (closure D) → ContinuousOn g (closure D) →
    MapsTo f (closure D) V → MapsTo g (closure D) V →
    (∀ z ∈ frontier D, Geometry.hyperbolicDistance V (f z) (g z) ≤ C) →
    ∀ z ∈ closure D, Geometry.hyperbolicDistance V (f z) (g z) ≤ C

end Specs.YeChenExp.LDistanceMaximum
