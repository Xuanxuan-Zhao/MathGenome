import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NormalUltra
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open Filter Set D12Complex

namespace Specs.YeChenExp.LInitial

open Limits Scales LReturns NormalUltra

def returnComponent_simplyConnected_type : Prop :=
  ∀ {c U r s a}, a ∈ identityConvergenceSet c U r s →
    SimplyConnectedSpace (returnComponent c U r s a)

def returnComponent_omits_zero_type : Prop :=
  ∀ {c U r s a}, c ≠ 0 → IsScale U r → PositiveTime U s →
    a ∈ identityConvergenceSet c U r s → 0 ∉ returnComponent c U r s a

def initialIterates_compact_bounds_type : Prop :=
  ∀ {c U r s a}, c ≠ 0 → IsScale U r → PositiveTime U s →
    a ∈ identityConvergenceSet c U r s →
    ∀ {K : Set ℂ}, IsCompact K → K ⊆ returnComponent c U r s a →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U, ∀ j ≤ s n,
        InjOn (rescaledIterate c r (fun _ => j) n) K ∧
        ∀ z ∈ K, ‖deriv (rescaledIterate c r (fun _ => j) n) z /
          rescaledIterate c r (fun _ => j) n z‖ ≤ C

def initialIterate_limit_type : Prop :=
  ∀ {c U r s a j}, c ≠ 0 → IsScale U r → PositiveTime U s →
    a ∈ identityConvergenceSet c U r s → (∀ᶠ n in freeFilter U, j n ≤ s n) →
    let A := returnComponent c U r s a
    ∃ G : ℂ → Base.Sphere,
      SphericalCompactConvergesOn (freeFilter U) (fun _ => univ) A
        (fun n => sphereFinite ∘ rescaledIterate c r j n) G ∧
      ((∃ b : Base.Sphere, EqOn G (fun _ => b) A) ∨
        ∃ H : ℂ → ℂ, Base.UnivalentOn A H ∧ (∀ z ∈ A, H z ≠ 0) ∧
          EqOn G (sphereFinite ∘ H) A ∧
          HolomorphicConvergesOn (freeFilter U) (fun _ => univ) A
            (rescaledIterate c r j) H)

end Specs.YeChenExp.LInitial
