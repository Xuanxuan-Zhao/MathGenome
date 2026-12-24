import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInitial

open Filter Set D12Complex

namespace Specs.YeChenExp.LInitialIso

open Limits Scales LReturns

/-- A univalent initial limit identifies two full components of the identity
convergence set, with inverse given by the complementary initial time. -/
def initialIterate_biholomorphic_type : Prop :=
  ∀ {c U r s a j} {H : ℂ → ℂ}, c ≠ 0 → IsScale U r → PositiveTime U s →
    a ∈ identityConvergenceSet c U r s → (∀ᶠ n in freeFilter U, j n ≤ s n) →
    let A := returnComponent c U r s a
    HolomorphicConvergesOn (freeFilter U) (fun _ => univ) A (rescaledIterate c r j) H →
    InjOn H A →
    H a ∈ identityConvergenceSet c U r s ∧
      let C := returnComponent c U r s (H a)
      ∃ G : ℂ → ℂ, BiholomorphicPair A C H G ∧
        HolomorphicConvergesOn (freeFilter U) (fun _ => univ) C
          (rescaledIterate c r (fun n => s n - j n)) G

end Specs.YeChenExp.LInitialIso
