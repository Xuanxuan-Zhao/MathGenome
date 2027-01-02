import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Collapse
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SmallForcing

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
universe u
namespace PC2D1.FND06.Absorption

/-- Finite sequences in the single tagged coordinate. -/
def sequences (l : ZFSet.{u}) :=
  ZFSet.sep (fun p => ∃ n ∈ ZFSet.omega, ∀ m,
    (∃ a, entry l m a ∈ p) ↔ m ∈ n) (product {l})

/-- The comparison is internal, including the graph witnessing density. -/
def tree (W : Set ZFSet.{u}) (l P R : W) :=
  ∃ A B T U : W, A.val = product {l.val} ∧ B.val = order A.val ∧
    T.val = sequences l.val ∧ U.val = order T.val ∧
    ∀ D S : W, Products.rectangle W P R A B D S →
      ∃ f : W, Dense.Emb (rel W) T U D S f

def possible (W : Set ZFSet.{u}) (P R : ZFSet.{u}) (V : Set ZFSet.{u}) :=
  ∃ G, generic W P R G ∧ V = extension W P G

def followed (W : Set ZFSet.{u}) (P R Q S : ZFSet.{u}) (V : Set ZFSet.{u}) :=
  ∃ G, generic W P R G ∧ possible (extension W P G) Q S V

namespace Expected

def trees : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ δ : ZFSet.{u}) (P R o : W),
    context W κ → δ ∈ κ → forcing W P.val R.val o.val → ChainCondition.small W κ P.val →
    ∃ l I J : W, l.val ∈ above κ δ ∧ regularUncountable (rel W) l ∧
      I.val = initial κ δ ∧ J.val = order I.val ∧
      SmallForcing.Small (rel W) l I ∧ SmallForcing.Small (rel W) l P ∧
      tree W l I J ∧ tree W l P R

def absorption : Prop :=
  ∀ (W : Set ZFSet.{u}) (κ δ : ZFSet.{u}) (P R o : W),
    context W κ → δ ∈ κ → forcing W P.val R.val o.val → ChainCondition.small W κ P.val →
    ∀ V, followed W P.val R.val (tail κ δ) (order (tail κ δ)) V ↔
      possible W (full κ) (order (full κ)) V

end Expected
end PC2D1.FND06.Absorption
