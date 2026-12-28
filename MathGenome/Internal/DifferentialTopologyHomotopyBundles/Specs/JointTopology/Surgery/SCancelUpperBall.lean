import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelSignedModel

namespace JointTopology.Cancellation
open HandleData SurgeryData FlowCollar Set Filter Topology
universe u

open FramedFilling
open scoped ContDiff

def SignedModel.smoothBallsType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (_ : Collared C) (S : Step C.outgoing D.outgoing a),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ p : Prepared S.endMap N,
    ∃ (T : Balls k q p.r p.w) (U : Set (V q × V (k+1))) (W : Set (V q × Radial.Space k)),
      (∀ z : V q, ‖z‖ < p.ρ → ∀ v : V (k+1), ‖v‖ = 1 → T.toBall z v = p.T.toBall z v) ∧
      IsOpen U ∧ IsOpen W ∧
      (∀ z : V q, ‖z‖ < p.ρ → ∀ v : V (k+1), ‖v‖ ≤ 1 → (z,v) ∈ U) ∧
      (∀ z : V q, ‖z‖ < p.ρ → ∀ x ∈ CancelData.B p.r p.w z, (z,x) ∈ W) ∧
      ContDiffOn ℝ ∞ (Function.uncurry T.toBall) U ∧
      ContDiffOn ℝ ∞ (Function.uncurry T.inv) W

end JointTopology.Cancellation
