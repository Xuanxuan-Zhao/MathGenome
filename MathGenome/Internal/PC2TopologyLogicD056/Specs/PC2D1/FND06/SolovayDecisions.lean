import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.NewGround

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.GroundCodes PC2D1.FND06.BorelForcing

namespace PC2D1.FND06.SolovayDecisions

/-- Lift the six tables from the cut model into the final model. -/
def promote {M V : Set ZFSet.{u}} (i : M ⊆ V) (c : Code M) : Code V :=
  ⟨Set.inclusion i c.nodes, Set.inclusion i c.edges, Set.inclusion i c.root,
   Set.inclusion i c.neg, Set.inclusion i c.indices, Set.inclusion i c.digits⟩

/-- Ground parameters may include any finite tuple of ordinals and a real.
The variable none denotes the input Cantor real. The exceptional cover and
the interpretation of the Borel approximant are internal to the extension. -/
def Expected.decisions : Prop :=
  ∀ (M : Set ZFSet.{u}) [Nonempty M] (κ δ G : ZFSet.{u}), context M κ → δ ∈ κ →
    generic M (tail κ δ) (order (tail κ δ)) G →
    let V := extension M (tail κ δ) G
    ∃ i : M ⊆ V, ∀ (o a : M), leastInductive (rel M) o → Two (rel M) a →
    ∀ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → M) (I : Ideal),
    let w := Set.inclusion i o
    let b := Set.inclusion i a
    letI : Nonempty V := ⟨w⟩
    ∃ c : Code M, Valid (rel M) o c ∧ Valid (rel V) w (promote i c) ∧
      ∃ f : V, Cover (rel V) w b I f ∧
        ∀ x : V, finiteSeq (rel V) b w x →
          (¬ Avoids I M o a x.val → Covered (rel V) w I f x) ∧
          (Avoids I M o a x.val →
            (Core.satisfies (rel V) φ (fun j => j.elim x (Set.inclusion i ∘ v)) ↔
              Holds (rel V) w (promote i c) x))

end PC2D1.FND06.SolovayDecisions
