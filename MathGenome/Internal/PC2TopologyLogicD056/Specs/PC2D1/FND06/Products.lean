import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Forcing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D03_03

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
universe u
namespace PC2D1.FND06.Products

abbrev traceG (W : Set ZFSet.{u}) (G : ZFSet.{u}) : Set W := {a | a.val ∈ G}

variable (W : Set ZFSet.{u})
def linked (P R Q S f : W) (G K : ZFSet.{u}) :=
  generic W P.val R.val G ∧ generic W Q.val S.val K ∧
  traceG W K = Dense.upward (rel W) Q S f (traceG W G) ∧
  traceG W G = Reduction.back (rel W) f (traceG W K) ∧
  extension W P.val G = extension W Q.val K

def successive (P R Q S I J : W) (G H K : ZFSet.{u}) :=
  generic W P.val R.val G ∧ generic W I.val J.val K ∧
  (∃ U V, valuation G Q.val U ∧ valuation G S.val V ∧ generic (extension W P.val G) U V H) ∧
  (∀ a : W, a.val ∈ K ↔ rel W a I ∧ ∃ p x : W, kuratowski (rel W) p x a ∧
    p.val ∈ G ∧ ∃ y ∈ H, valuation G x.val y) ∧
  (∀ y, y ∈ H ↔ ∃ a : W, a.val ∈ K ∧ ∃ p x : W,
    kuratowski (rel W) p x a ∧ valuation G x.val y) ∧
  extension W I.val K = {z | ∃ U, valuation G Q.val U ∧ z ∈ extension (extension W P.val G) U H}

def rectangle (P R Q S D T : W) :=
  isProduct (rel W) P Q D ∧ Core.Forcing.isPreorder (rel W) D T ∧
  ∀ a b p x q y, rel W a D → rel W b D → kuratowski (rel W) p x a →
    kuratowski (rel W) q y b →
    (graphValue (rel W) T a b ↔ graphValue (rel W) R p q ∧ graphValue (rel W) S x y)

/-- Entries encode an index and a non-top value. Missing coordinates stand for top.
The index map and local orders can be chosen independently of the set coding. -/
def finiteProduct (idx : ZFSet.{u} → ZFSet.{u}) (allowed : Set ZFSet.{u})
    (le : ZFSet.{u} → ZFSet.{u} → Prop) (A : Set ZFSet.{u}) (P R : W) :=
  (∀ x : ZFSet.{u}, x ∈ P.val ↔ x.toSet.Finite ∧
    (∀ i ∈ x, i ∈ allowed ∧ idx i ∈ A) ∧ Set.InjOn idx x.toSet) ∧
  ∀ x y : W, rel W x P → rel W y P → (graphValue (rel W) R x y ↔
    ∀ j ∈ y.val, ∃ i ∈ x.val, idx i = idx j ∧ le i j)

namespace Expected
def library : Prop := Specs.JointFoundations.FND02.D03.product_type.{u+1} ∧
  Specs.JointFoundations.FND02.D03.iteration_type.{u} ∧
  Specs.JointFoundations.FND02.TwoStep.ground_type.{u+1}

def denseEmbedding : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W], ground W → ∀ P R Q S f : W,
    Dense.Emb (rel W) P R Q S f →
    (∀ G, generic W P.val R.val G → ∃ K, linked W P R Q S f G K) ∧
    (∀ K, generic W Q.val S.val K → ∃ G, linked W P R Q S f G K)

def iteration : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (P R o : W), forcing W P.val R.val o.val →
    ∀ C, Programs.{u} C → ∀ Q S t, Core.TwoStep.Factor (rel W) C P R Q S t →
    ∀ B I J, Core.TwoStep.Iteration (rel W) C P R Q S B I J →
    (∀ G, generic W P.val R.val G → ∃ U V, valuation G Q.val U ∧ valuation G S.val V ∧
      ∀ H, generic (extension W P.val G) U V H → ∃ K, successive W P R Q S I J G H K) ∧
    ∀ K, generic W I.val J.val K → ∃ G H, successive W P R Q S I J G H K

def product : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (P R o Q S t : W),
    forcing W P.val R.val o.val → forcing W Q.val S.val t.val →
    ∃ D T, rectangle W P R Q S D T ∧
      (∀ G H, generic W P.val R.val G → generic (extension W P.val G) Q.val S.val H →
        generic W D.val T.val (ZFSet.prod G H) ∧
        extension W D.val (ZFSet.prod G H) = extension (extension W P.val G) Q.val H) ∧
      ∀ K, generic W D.val T.val K → ∃ G H, generic W P.val R.val G ∧
        generic (extension W P.val G) Q.val S.val H ∧ K = ZFSet.prod G H ∧
        extension W D.val K = extension (extension W P.val G) Q.val H

/-- Arbitrary binary partitions in either order, iteratable for further blocks. -/
def grouping : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W], ground W → ∀ idx allowed le A B, Disjoint A B →
    ∀ P R Q S D T U V, finiteProduct W idx allowed le A P R →
      finiteProduct W idx allowed le B Q S → finiteProduct W idx allowed le (A ∪ B) U V →
      rectangle W P R Q S D T → Core.Forcing.isPreorder (rel W) U V →
      ∃ f, Dense.Emb (rel W) D T U V f ∧ ∀ a b : W, graphValue (rel W) f a b ↔
        rel W a D ∧ ∃ x y : W, kuratowski (rel W) x y a ∧ b.val = x.val ∪ y.val
end Expected
end PC2D1.FND06.Products
