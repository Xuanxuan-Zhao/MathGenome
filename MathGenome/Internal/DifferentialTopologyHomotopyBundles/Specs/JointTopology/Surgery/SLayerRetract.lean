import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCore
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_2

noncomputable section
namespace JointTopology.LayerData
open HandleData SurgeryData CoreData Set Topology
universe u

/-- Outward graph in the common normal square. -/
def seamMotion : Prop :=
  ∀ (r : ℝ) (φ : ℝ → ℝ), (∀ w, |w| ≤ φ w) →
    let D := Corners.rounded (fun w => -φ w) r
    angle r ⊆ D ∧
    ∃ H : unitInterval × D → D,
      Strong {p | p.val ∈ angle r} H ∧
      ∀ t p, let a := p.val.1
             let b := p.val.2
             let y := (H (t,p)).val
             y.1 - y.2 = a-b ∧
             y.1 + y.2 = (1-t.val)*(a+b) + t.val*max (a+b) (-|a-b|)

variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M}

def cells (f : W.X → Y.X) (ms : List (Mark L Y k q)) : Set Y.X :=
  range f ∪ {y | ∃ m ∈ ms, y ∈ m.2 '' core k q}

/-- The finite closed cover presents the attachment with its subspace
topology. The meet formula specifies the restriction to the sphere
by setting the second coordinate to zero. -/
def marked (F : Face W L) (f : W.X → Y.X) (ms : List (Mark L Y k q)) : Prop :=
  IsClosedEmbedding f ∧
  (∀ m ∈ ms, IsClosedEmbedding m.2 ∧
    ∀ x p, f x = m.2 p ↔ ∃ z, F.map (m.1.a z) = x ∧ wall z = p) ∧
  ms.Pairwise (fun a b => Disjoint (range a.2) (range b.2))

def batchMotion : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {G : Face Y M} {f ms}, Batch F k q G f ms →
    marked F f ms ∧ (∀ y, y ∈ range f ∨ ∃ m ∈ ms, y ∈ range m.2) ∧
    ∃ (H : unitInterval × Y.X → Y.X) (B : unitInterval × Handle k q → Handle k q),
      Strong (cells (W := W) f ms) H ∧ Strong (range wall ∪ core k q) B ∧
      ∀ m ∈ ms, ∀ t p, H (t,m.2 p) = m.2 (B (t,p))

def blocks (P : HandleLayer F G k q) : List (Mark L Y k q) :=
  P.marks.map (fun m => (m.1,P.afterStrip ∘ m.2))

/-- Either a compact starting stage, or the usual closed cut of a glued
product collar. For no strip the latter is automatic. -/
def layerMotion : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {G : Face Y M} (P : HandleLayer F G k q),
    (CompactSpace W.X ∨ IsClosed (range P.afterStrip)) →
    marked F P.old (blocks P) ∧
    (∃ H, Strong (range P.afterStrip) H) ∧
    ∃ H, Strong (cells (W := W) P.old (blocks P)) H

/-- For any topological insertion by gluing, including noncompact bases. -/
def gluedCut : Prop :=
  ∀ {d : ℕ} {M : Closed.{u} d} {W Y : Body.{u} (d+1)} (s : Layer W Y M),
    IsQuotientMap (Sum.elim s.old s.strip) → IsClosed (range s.old)


def axis (k q : ℕ) (x : Disk k) : Handle k q :=
  (x,⟨0,by simp⟩)

/-- Closed-set universal property of the adjunction, using closedness
in the ambient body since the finite cell union is closed there. -/
def cellTopology : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {f : W.X → Y.X} {ms : List (Mark L Y k q)}, marked F f ms →
    (∀ m ∈ ms, IsClosedEmbedding (m.2 ∘ axis k q) ∧
      ∀ x v, f x = m.2 (axis k q v) ↔
        ∃ h : ‖v.val‖ = 1, F.map (m.1.a (⟨v.val,h⟩,(axis k q v).2)) = x) ∧
    ∀ T : Set Y.X, T ⊆ cells (W := W) f ms →
      (IsClosed T ↔ IsClosed (f ⁻¹' T) ∧
        ∀ m ∈ ms, IsClosed ((m.2 ∘ axis k q) ⁻¹' T))

def unionPieces (f : W.X → Y.X) (ms : List (Mark L Y k q)) : Set Y.X :=
  range f ∪ {y | ∃ m ∈ ms, y ∈ range m.2}

/-- The original pieces sit in the rounded body. The second summand
is the common product chart (the seam can be a disjoint sum).
Use the gluing topology on the union with that chart. -/
def outward : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {f : W.X → Y.X} {ms : List (Mark L Y k q)}, marked F f ms →
    ∀ (Z : Type u) [TopologicalSpace Z] (r : ℝ) (φ : ℝ → ℝ), (∀ w, |w| ≤ φ w) →
    let D := Corners.rounded (fun w => -φ w) r
    let U := unionPieces (W := W) f ms
    ∀ j : Z × D → Y.X, Function.Injective j →
      IsQuotientMap (Sum.elim (Subtype.val : U → Y.X) j) →
      (∀ z p, j (z,p) ∈ U ↔ p.val ∈ angle r) →
      (∃ H, Strong U H ∧ ∀ t z p, ∃ b : D, H (t,j (z,p)) = j (z,b) ∧
        b.val.1 - b.val.2 = p.val.1 - p.val.2 ∧
        b.val.1 + b.val.2 = (1-t.val)*(p.val.1+p.val.2) +
          t.val*max (p.val.1+p.val.2) (-|p.val.1-p.val.2|)) ∧
      ∃ H, Strong (cells (W := W) f ms) H

/-- Collapse a subsequent strip or recover the old stage from a smaller
cut by the same product construction. -/
def stripMotion : Prop :=
  ∀ {d : ℕ} {M : Closed.{u} d} {X Y : Body.{u} (d+1)}
    {F : Face X M} {G : Face Y M} {j : X.X → Y.X}, Extension F G j →
    (CompactSpace X.X ∨ IsClosed (range j)) →
    IsClosedEmbedding j ∧ (∃ H, Strong (range j) H) ∧
    ∀ S : Set X.X, (∃ H, Strong S H) → ∃ K, Strong (j '' S) K

/-- Glue a product change to the common exterior E, which may include
both the smaller cut and every core. The overlap condition states
agreement of the two identifications on the unchanged part. -/
def compareCuts : Prop :=
  ∀ {E A B X Y : Type u} [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (i : E → X) (j : E → Y) (a : A → X) (b : B → Y) (e : A ≃ₜ B),
    Function.Injective i → Function.Injective j →
    Function.Injective a → Function.Injective b →
    IsQuotientMap (Sum.elim i a) → IsQuotientMap (Sum.elim j b) →
    (∀ z p, i z = a p ↔ j z = b (e p)) →
    ∃ h : X ≃ₜ Y, (∀ z, h (i z) = j z) ∧ (∀ p, h (a p) = b (e p)) ∧
      ∀ S : Set X, (∃ H, Strong S H) → ∃ K, Strong (h '' S) K

end JointTopology.LayerData
