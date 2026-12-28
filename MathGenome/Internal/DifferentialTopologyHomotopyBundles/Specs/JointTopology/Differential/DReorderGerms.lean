import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.Reorder
open HandleData Set
universe u

def absorbGermType : Prop :=
  ∀ {d : ℕ} {A L : Closed.{u} d} (C : Cobordism A L)
    {Y : Body.{u} (d+1)} {M : Closed.{u} d} (s : Layer C.W Y M),
    Disjoint (range C.incoming.map) (range (Subtype.val ∘ s.foot)) →
    ∃ e, IsDiffeomorphism C.W.smooth Y.smooth e ∧
      ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn e s.old U

def compareGermType : Prop :=
  ∀ {d k q : ℕ} {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    Disjoint (range C.incoming.map) (range a) →
    Disjoint (s.old '' range C.incoming.map) s.rounding.zone →
    Disjoint (t.old '' range C.incoming.map) t.rounding.zone →
    ∃ e, IsDiffeomorphism Y.smooth Z.smooth e ∧
      ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn (e ∘ s.old) t.old U

end JointTopology.Reorder
