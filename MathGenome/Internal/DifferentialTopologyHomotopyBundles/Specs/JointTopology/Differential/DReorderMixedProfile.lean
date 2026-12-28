import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRoundCompare

namespace JointTopology.Reorder.Mixed
open HandleData Set
universe u

def compareProfilesType : Prop :=
  ∀ {d k q : ℕ}, 0 < k → 0 < q →
  ∀ {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    Disjoint (range C.incoming.map) (range a) →
    Disjoint (s.old '' range C.incoming.map) s.rounding.zone →
    Disjoint (t.old '' range C.incoming.map) t.rounding.zone →
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ Q : RoundCompare.Profile e,
      ∀ (u : Attachment C.W Y a) (v : Attachment C.W Z a),
      u.toPushout = s.toPushout → v.toPushout = t.toPushout →
      u.rounding.radius = s.rounding.radius → v.rounding.radius = t.rounding.radius →
      HEq u.rounding.left s.rounding.left → HEq u.rounding.right s.rounding.right →
      HEq v.rounding.left t.rounding.left → HEq v.rounding.right t.rounding.right →
      u.rounding.graph = (fun w => -Q.f w) → v.rounding.graph = (fun w => -Q.f w) →
      ∃ f, IsDiffeomorphism Y.smooth Z.smooth f ∧
        EqOn (f ∘ u.old) v.old (range C.incoming.map)

end JointTopology.Reorder.Mixed
