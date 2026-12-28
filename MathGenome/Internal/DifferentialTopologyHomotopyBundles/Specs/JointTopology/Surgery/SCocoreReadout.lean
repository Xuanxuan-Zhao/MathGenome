import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_5

noncomputable section
namespace JointTopology.Cocore
open CategoryTheory Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec P202Specs.RelativeSingularChains P202Specs.SpheresDisks

def product (k q : ℕ) : Pair.{0} :=
  ⟨TopCat.of (Handle k q), {x | x.1.val ≠ 0}⟩

def normal (k q : ℕ) : product k q ⟶ punctured k :=
  ⟨TopCat.ofHom ⟨fun x : Handle k q => x.1.val, continuous_fst.subtype_val⟩, fun _ h => h⟩

/-- Work at the cut before the optional product collar. The excision isomorphism
uses the closed product, with the entire open first-factor interior available
as a relative neighborhood, even over the boundary of the second disk. -/
def readoutType : Prop :=
  ∀ {B E : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace E]
    [ConnectedSpace E] {p : E → B}, regularCover p →
    ∀ {d k q : ℕ}, 1 ≤ k → ∀ {L M : Closed.{0} d} {W Y : Body (d+1)}
      {F : Face W L} {G : Face Y M} {f ms}, Batch F k q G f ms →
    ∀ {j : Y.X → B}, IsEmbedding j →
    let I := {m // m ∈ ms}
    let Q := liftedPair p (range j) (j '' range f)
    ∀ l : I → Handle k q → E, (∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2) →
    ∀ i : I × deckGroup p,
    let b := i.2.val ∘ l i.1
    let Z := b '' {x : Handle k q | x.1.val = 0}
    let T : Pair := ⟨Q.space, {x | x.val ∉ Z}⟩
    IsOpen {y : Q.space | y.val ∈ b '' {x : Handle k q | ‖x.1.val‖ < 1}} ∧
    ∃ (r : Q ⟶ T) (u : product k q ⟶ T),
      r.map = 𝟙 _ ∧ (∀ x, (u.map x).val = b x) ∧
      ∃ e : IsIso (pushH k u),
      letI := e
      let read := pushH k r ≫ inv (pushH k u) ≫ pushH k (normal k q)
      ∀ a : I × deckGroup p, ∀ c : diskPair k ⟶ Q,
        (∀ x, (c.map x).val = a.2.val (l a.1 (axis k q (OneLayer.coord k x)))) →
        ∀ z : H (diskPair k) k,
          (a = i → read (pushH k c z) = pushH k (intoLocal k) z) ∧
          (a ≠ i → read (pushH k c z) = 0)

/-- The endpoint of this lifted strong deformation projects every lifted
upper attaching map by composition, fixing all handles at the cut. -/
def collarType : Prop :=
  ∀ {B E : Type} [TopologicalSpace B] [TopologicalSpace E] {p : E → B}, regularCover p →
    ∀ {d : ℕ} {M : Closed.{0} d} {X Y : Body (d+1)}
      {F : Face X M} {G : Face Y M} {s}, Extension F G s →
    (CompactSpace X.X ∨ IsClosed (range s)) →
    ∀ {j : Y.X → B}, IsEmbedding j →
    let D := fullLift p (range j)
    IsEmbedding (j ∘ s) ∧
    ∃ K : unitInterval × D → D, CoreData.Strong {x | p x.val ∈ j '' range s} K ∧
      ∀ m (x : D), p x.val = j (G.map m) →
        p (K (1,x)).val = j (s (F.map m))

/-- The specified product coordinates, constant for a skipped collar. -/
def level {d : ℕ} {M : Closed.{0} d} {X Y : Body (d+1)}
    {F : Face X M} {G : Face Y M} {s} (ex : Extension F G s)
    (m : M.X) (h : unitInterval) : Y.X := by
  cases ex with
  | skip => exact F.map m
  | strip _ t _ _ => exact t.strip (m,h)

/-- The same lifted retraction follows the vertical path starting at each
chosen lift, including the top at height one. -/
def verticalCollarType : Prop :=
  ∀ {B E : Type} [TopologicalSpace B] [TopologicalSpace E] {p : E → B}, regularCover p →
    ∀ {d : ℕ} {M : Closed.{0} d} {X Y : Body (d+1)}
      {F : Face X M} {G : Face Y M} {s} (ex : Extension F G s),
    (CompactSpace X.X ∨ IsClosed (range s)) →
    ∀ {j : Y.X → B}, IsEmbedding j →
    let D := fullLift p (range j)
    IsEmbedding (j ∘ s) ∧
    ∃ K : unitInterval × D → D, CoreData.Strong {x | p x.val ∈ j '' range s} K ∧
      (∀ m (x : D), p x.val = j (G.map m) →
        p (K (1,x)).val = j (s (F.map m))) ∧
      ∀ m h (x : D), p x.val = j (level ex m h) →
        ∀ u, p (K (u,x)).val = j (level ex m (h * unitInterval.symm u))

end JointTopology.Cocore
