import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorderLower

namespace JointTopology.ReorderData
open HandleData SurgeryData
universe u

def absorbLowerStripType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (_m : Matching P.lower P.upper) (_i : Index P.lower),
  CompactSpace P.lower.cut.X ∧
  ∃ g : P.lower.cut.X → P.intermediate.W.X,
    IsDiffeomorphism P.lower.cut.smooth P.intermediate.W.smooth g ∧
    g ∘ P.lower.outgoing.map = P.intermediate.outgoing.map ∧
    g ∘ P.lower.beforeStrip ∘ P.initial.incoming.map = P.intermediate.incoming.map

end JointTopology.ReorderData
