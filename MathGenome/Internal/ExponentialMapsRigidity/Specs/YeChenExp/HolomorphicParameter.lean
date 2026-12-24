import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Beltrami
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Resolvent
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section

open Filter D12Complex
open scoped Topology

namespace Specs.YeChenExp.HolomorphicParameter

open Base WeakData Resolvent

/-- The normalized Beltrami family is holomorphic at each finite point and
continuous, together with its inverse, in both stated convergence topologies. -/
def holomorphic_parameter_type : Prop :=
  ∀ ν : SphereBeltramiCoefficient, IsMeasurableBeltrami ν →
    (∃ k : ℝ, BeltramiBound ν k) →
    let D := {t : ℂ | ‖t‖ * coefficientNorm ν < 1}
    ∃ H : ℂ → Sphere ≃ₜ Sphere,
      H 0 = Homeomorph.refl Sphere ∧
      (∀ t ∈ D, IsNormalizedBeltramiSolution (fun z => t * ν z) (H t)) ∧
      (∀ z : ℂ, DifferentiableOn ℂ (fun t => finiteCoordinate (H t (sphereFinite z))) D) ∧
      ∀ t ∈ D,
        (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[D] t, ∀ p : Sphere,
          chordal (H s p) (H t p) < ε ∧ chordal ((H s).symm p) ((H t).symm p) < ε) ∧
        TendstoLocallyUniformly (fun s z => finiteCoordinate (H s (sphereFinite z)))
          (fun z => finiteCoordinate (H t (sphereFinite z))) (𝓝[D] t) ∧
        TendstoLocallyUniformly (fun s z => finiteCoordinate ((H s).symm (sphereFinite z)))
          (fun z => finiteCoordinate ((H t).symm (sphereFinite z))) (𝓝[D] t)

end Specs.YeChenExp.HolomorphicParameter
