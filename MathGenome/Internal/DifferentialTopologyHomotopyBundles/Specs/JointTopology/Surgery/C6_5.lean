import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDeckHomology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SLayerLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDiskCopies

noncomputable section
namespace JointTopology.OneLayer
open CategoryTheory Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation

def coord (k : ℕ) (x : disk k) : HandleData.Disk k :=
  ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩

/-- The closed cut covers arbitrary glued product collars (LayerRetract.gluedCut).
Use the full lift, even if the lifted stages are disconnected. -/
def statement : Prop :=
  ∀ {B E : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [ConnectedSpace E] {p : E → B}, regularCover p →
    ∀ {d k q : ℕ} {L M : Closed.{0} d} {W Y : Body (d+1)}
      {F : Face W L} {G : Face Y M} (P : HandleLayer F G k q),
    (CompactSpace W.X ∨ IsClosed (range P.afterStrip)) →
    ∀ {j : Y.X → B}, IsEmbedding j →
    let I := {m // m ∈ blocks P}
    let V := range j
    let A := j '' range P.old
    let Q := liftedPair p V A
    let lift := fun l : I → Handle k q → E =>
      ∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2
    (∀ n : ℤ, n ≠ k → Subsingleton (H Q n)) ∧
    (∃ l, lift l) ∧
    ∀ l, lift l →
      (∀ i, ∀ a : Handle k q → E, Continuous a → p ∘ a = j ∘ i.val.2 →
        ∃! g : deckGroup p, g.val ∘ l i = a) ∧
      ∀ o : I → H (punctured k) k, (∀ i, IsGenerator ℤ (o i)) →
      ∃ (z : I → H (diskPair k) k) (c : I → (diskPair k ⟶ Q)),
        (∀ i, IsGenerator ℤ (z i) ∧ pushH k (intoLocal k) (z i) = o i) ∧
        (∀ i x, ((c i).map x).val = l i (axis k q (coord k x))) ∧
        ∃ m : Module (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
          letI := m
          (∀ (r : MonoidAlgebra ℤ (deckGroup p)) (x : H Q k), r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x) ∧
          ∃ b : Module.Basis I (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
            (∀ i, b i = pushH k (c i) (z i)) ∧
            ∀ i (g : deckGroup p), MonoidAlgebra.single g (1 : ℤ) • b i =
              pushH k (c i ≫ (pairAction p V A g).asHom) (z i)

/-- Homology with the original marks embedded by j into the whole stage V. -/
def calculation {B E : Type} [TopologicalSpace E] (p : E → B)
    {d k q : ℕ} {L : Closed.{0} d} {W X : Body (d+1)}
    (f : W.X → X.X) (ms : List (Mark L X k q)) (j : X.X → B) (V : Set B) : Prop :=
    let I := {m // m ∈ ms}
    let A := j '' range f
    let Q := liftedPair p V A
    let lift := fun l : I → Handle k q → E =>
      ∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2
    (∀ n : ℤ, n ≠ k → Subsingleton (H Q n)) ∧
    (∃ l, lift l) ∧
    ∀ l, lift l →
      (∀ i, ∀ a : Handle k q → E, Continuous a → p ∘ a = j ∘ i.val.2 →
        ∃! g : deckGroup p, g.val ∘ l i = a) ∧
      ∀ o : I → H (punctured k) k, (∀ i, IsGenerator ℤ (o i)) →
      ∃ (z : I → H (diskPair k) k) (c : I → (diskPair k ⟶ Q)),
        (∀ i, IsGenerator ℤ (z i) ∧ pushH k (intoLocal k) (z i) = o i) ∧
        (∀ i x, ((c i).map x).val = l i (axis k q (coord k x))) ∧
        ∃ m : Module (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
          letI := m
          (∀ (r : MonoidAlgebra ℤ (deckGroup p)) (x : H Q k), r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x) ∧
          ∃ b : Module.Basis I (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
            (∀ i, b i = pushH k (c i) (z i)) ∧
            ∀ i (g : deckGroup p), MonoidAlgebra.single g (1 : ℤ) • b i =
              pushH k (c i ≫ (pairAction p V A g).asHom) (z i)

/-- The unmodified summands together with the outward graph chart present
the rounded cut X. Z may be a disjoint union of seams or empty. The optional
strip follows that cut. Neither the old stage nor the cores are reparametrized. -/
def retainedStatement : Prop :=
  ∀ {B E : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [ConnectedSpace E] {p : E → B}, regularCover p →
    ∀ {d k q : ℕ} {L M : Closed.{0} d} {W X Y : Body (d+1)}
      {F : Face W L} {G : Face X M} {G' : Face Y M}
      {f : W.X → X.X} {ms : List (Mark L X k q)}, marked F f ms →
    ∀ (Z : Type) [TopologicalSpace Z] (r : ℝ) (φ : ℝ → ℝ), (∀ w, |w| ≤ φ w) →
    let D := Corners.rounded (fun w => -φ w) r
    let U := unionPieces (W := W) f ms
    ∀ a : Z × D → X.X, Function.Injective a →
      IsQuotientMap (Sum.elim (Subtype.val : U → X.X) a) →
      (∀ z b, a (z,b) ∈ U ↔ b.val ∈ angle r) →
    ∀ {s : X.X → Y.X}, Extension G G' s →
      (CompactSpace X.X ∨ IsClosed (range s)) →
    ∀ {j : Y.X → B}, IsEmbedding j →
      calculation (W := W) p f ms (j ∘ s) (range j)

end JointTopology.OneLayer
