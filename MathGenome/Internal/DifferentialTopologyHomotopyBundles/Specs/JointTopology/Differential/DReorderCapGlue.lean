import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.Reorder.Cap
open HandleData SmoothManifolds Set Filter Topology
universe u

def Regular {d : ℕ} (Y Z : Body.{u} (d+1)) (f : Y.X → Z.X) (y : Y.X) : Prop :=
  map f (𝓝 y) = 𝓝 (f y) ∧ (∃ U ∈ 𝓝 y, InjOn f U) ∧
    ∀ {m} {D : Set (ModelData.Euclidean m)} (p : D → Y.X) (x : D), p x = y → ContinuousAt p x →
      (charts Y.smooth D p x ↔ charts Z.smooth D (f ∘ p) x)

def glueType : Prop :=
  ∀ {d k : ℕ} {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k 0 → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a),
    0 < k → Disjoint (range C.incoming.map) (range a) →
    (∀ x, matchesAt (charts C.W.smooth) (charts Y.smooth) s.old x) →
    (∀ x, matchesAt (charts C.W.smooth) (charts Z.smooth) t.old x) →
    range s.block ⊆ BoundaryData.manifoldInterior Y.smooth →
    ∀ (f : Y.X → Z.X) (U : Set Y.X), f ∘ s.block = t.block → IsOpen U →
    range s.block ⊆ U → InjOn f U → (∀ x ∈ U, Regular Y Z f x) →
    (∀ {m : C.W.X → C.W.X}, EqOn m id (boundary C.W.smooth) →
      (∀ x ∈ boundary C.W.smooth, ∀ᶠ y in 𝓝 x, Regular C.W C.W m y) →
      ∃ H, IsDiffeomorphism C.W.smooth C.W.smooth H ∧
        ∀ x ∈ boundary C.W.smooth, H =ᶠ[𝓝 x] m) →
    ∃ e, IsDiffeomorphism Y.smooth Z.smooth e ∧ EqOn (e ∘ s.old) t.old (range C.incoming.map)

end JointTopology.Reorder.Cap
