import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.Reorder.Mixed
open HandleData Set
universe u

def alignSidesType : Prop :=
  ∀ {d k q : ℕ}, 0 < k → 0 < q →
  ∀ {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    Disjoint (range C.incoming.map) (range a) →
    Disjoint (s.old '' range C.incoming.map) s.rounding.zone →
    Disjoint (t.old '' range C.incoming.map) t.rounding.zone →
    ∃ (F : C.W.X ≃ₜ C.W.X) (G : Handle k q ≃ₜ Handle k q) (b : ℝ),
      0 < b ∧ b ≤ s.rounding.radius ∧ b ≤ t.rounding.radius ∧
      (∀ x, matchesAt (charts C.W.smooth) (charts C.W.smooth) F x) ∧
      (∀ y, matchesAt (handlePlots k q) (handlePlots k q) G y) ∧
      EqOn F id (range C.incoming.map) ∧
      (∀ x y, s.old x = s.block y ↔ t.old (F x) = t.block (G y)) ∧
      (∀ (z : Rim k q) (w : Plane), w ∈ square b →
        ∀ (hs : w ∈ leftHalf s.rounding.radius) (ht : w ∈ leftHalf t.rounding.radius),
          F (s.rounding.left (z,⟨w,hs⟩)) = t.rounding.left (z,⟨w,ht⟩)) ∧
      (∀ (z : Rim k q) (w : Plane), w ∈ square b →
        ∀ (hs : w ∈ quadrant s.rounding.radius) (ht : w ∈ quadrant t.rounding.radius),
          G (s.rounding.right (z,⟨w,hs⟩)) = t.rounding.right (z,⟨w,ht⟩))

end JointTopology.Reorder.Mixed
