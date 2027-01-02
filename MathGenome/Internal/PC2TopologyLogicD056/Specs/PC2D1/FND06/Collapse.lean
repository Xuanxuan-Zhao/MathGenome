import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChainCondition
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Products
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Antichains

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
universe u
namespace PC2D1.FND06.Collapse.Expected

def orders : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ : ZFSet.{u}), context W κ →
    indices κ ∈ W ∧ ∀ I ∈ W, I ⊆ indices κ →
      forcing W (product I) (order (product I)) top

def surjections : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ I G : ZFSet.{u}), context W κ → I ∈ W → I ⊆ indices κ →
    generic W (product I) (order (product I)) G →
    ∀ ξ ∈ I, ∃ f ∈ extension W (product I) G,
      graphOn Vmem f ZFSet.omega ∧ isRange Vmem f ξ ∧
      ∀ n a, graphValue Vmem f n a ↔ ∃ p ∈ G, entry ξ n a ∈ p

def homogeneous : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (I : ZFSet.{u}) (P R : W),
    ground W → P.val = product I → R.val = order P.val →
    ∀ p q : W, rel W p P → rel W q P →
      ∃ π, ForceTruth.Automorphism (rel W) P R π ∧
        Core.Forcing.compatible (rel W) P R (π p) q

def decision : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (I : ZFSet.{u}) (P R o : W),
    ground W → P.val = product I → R.val = order P.val → o.val = top →
    ∀ C, Programs.{u} C → ∀ {α : Type} (φ : Form α) (x v : α → W),
      (∀ i, checkName o.val (x i).val (v i).val) →
      let F := FormulaTruth.F C (rel W) P R v (ForcingSyntax.parse φ) Fin.elim0
      F o ∨ ForcingSyntax.negative (rel W) P R F o

def factorization : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ G δ : ZFSet.{u}), context W κ → δ ∈ κ →
    generic W (full κ) (order (full κ)) G →
    ∃ H K, generic W (initial κ δ) (order (initial κ δ)) H ∧
      generic (extension W (initial κ δ) H) (tail κ δ) (order (tail κ δ)) K ∧
      (∀ p ∈ full κ, p ∈ G ↔ project (below κ δ) p ∈ H ∧ project (above κ δ) p ∈ K) ∧
      extension W (full κ) G = extension (extension W (initial κ δ) H) (tail κ δ) K

def boundedReals : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ G : ZFSet.{u}), context W κ →
    generic W (full κ) (order (full κ)) G →
    ∀ x ∈ extension W (full κ) G, x ⊆ ZFSet.omega →
      ∃ δ ∈ κ, ∃ H, generic W (initial κ δ) (order (initial κ δ)) H ∧
        (∀ p ∈ initial κ δ, p ∈ H ↔ p ∈ G) ∧ x ∈ extension W (initial κ δ) H

end PC2D1.FND06.Collapse.Expected
