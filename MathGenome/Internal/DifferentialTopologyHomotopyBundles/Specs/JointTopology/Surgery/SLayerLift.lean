import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLayerRetract
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDeckAction

noncomputable section
namespace JointTopology.LayerLiftSpec
open HandleData SurgeryData CoreData LayerData Set Topology Surgery.SDeckAction.Spec
universe u v w

/-- Applies to each strong deformation in layerMotion, with the layer embedded
in an arbitrary ambient space. -/
def motion : Prop :=
  ∀ {B : Type u} {E : Type v} {Y : Type w}
    [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace Y]
    {p : E → B}, regularCover p → ∀ {j : Y → B}, IsEmbedding j →
    ∀ {A : Set Y} {H}, Strong A H →
    let D := fullLift p (range j)
    ∃ (r : D → Y) (K : unitInterval × D → D),
      Continuous r ∧ (∀ x, j (r x) = p x.val) ∧
      Strong {x | p x.val ∈ j '' A} K ∧
      (∀ t x, r (K (t,x)) = H (t,r x)) ∧
      ∀ (g : deckGroup p) t (x y : D), g.val x.val = y.val →
        g.val (K (t,x)).val = (K (t,y)).val

def copies : Prop :=
  ∀ {B : Type u} {E : Type v} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace E] [ConnectedSpace E] {p : E → B}, regularCover p →
    ∀ {k q : ℕ} {b : Handle k q → B}, IsEmbedding b →
    (∃ l : Handle k q → E, Continuous l ∧ p ∘ l = b) ∧
    ∀ l : Handle k q → E, Continuous l → p ∘ l = b →
      (∀ a : Handle k q → E, Continuous a → p ∘ a = b →
        ∃! g : deckGroup p, g.val ∘ l = a) ∧
      (∀ g : deckGroup p, IsClosedEmbedding (g.val ∘ l)) ∧
      (∀ y ∈ fullLift p (range b), ∃! g : deckGroup p, y ∈ range (g.val ∘ l)) ∧
      LocallyFinite (fun g : deckGroup p => range (g.val ∘ l)) ∧
      ∀ T : Set E, T ⊆ fullLift p (range b) →
        (IsClosed T ↔ ∀ g : deckGroup p, IsClosed ((g.val ∘ l) ⁻¹' T))

/-- The closed-set test in the ambient cover for the lifted cell attachment.
The old stage is taken in full, without any connectedness condition. -/
def attachment : Prop :=
  ∀ {B : Type u} {E : Type v} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace E] [ConnectedSpace E] {p : E → B}, regularCover p →
    ∀ {d k q : ℕ} {L : Closed.{w} d} {W Y : Body.{w} (d+1)}
      {F : Face W L} {f : W.X → Y.X} {ms : List (Mark L Y k q)}, marked F f ms →
    ∀ {j : Y.X → B}, IsEmbedding j →
    ∀ l : {m // m ∈ ms} → Handle k q → E,
    (∀ m, Continuous (l m) ∧ p ∘ l m = j ∘ m.val.2) →
    let A := fullLift p (j '' range f)
    let c := fun (m : {m // m ∈ ms}) (g : deckGroup p) => g.val ∘ l m ∘ axis k q
    (∀ m g x, c m g x ∈ A ↔ ‖x.val‖ = 1) ∧
    (∀ y, y ∈ fullLift p (j '' cells (W := W) f ms) ↔
      y ∈ A ∨ ∃ m g, y ∈ range (c m g)) ∧
    ∀ T : Set E, T ⊆ fullLift p (j '' cells (W := W) f ms) →
      ((∃ U, IsClosed U ∧ T = U ∩ fullLift p (range j)) ↔
        (∃ V, IsClosed V ∧ T ∩ A = V ∩ A) ∧ ∀ m g, IsClosed (c m g ⁻¹' T))

end JointTopology.LayerLiftSpec
