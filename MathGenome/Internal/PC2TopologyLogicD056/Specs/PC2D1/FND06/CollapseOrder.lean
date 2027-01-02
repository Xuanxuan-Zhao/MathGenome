import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceData
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Inaccessible
import Mathlib.SetTheory.ZFC.Ordinal

open JointFoundations.FND02
universe u
namespace PC2D1.FND06.CollapseOrder

/-- The cardinal hypothesis is evaluated inside the ground. The finite
graphs below are absolute and can also be used after changing ground. -/
def context (W : Set ZFSet.{u}) (κ : ZFSet.{u}) : Prop :=
  ForceData.ground W ∧ ∃ h : κ ∈ W,
    Core.inside ForceData.Vmem W (Core.stronglyInaccessible ()) (fun _ => ⟨κ,h⟩)

def indices (κ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun ξ => ξ.IsOrdinal ∧ ZFSet.omega ⊆ ξ) κ

def below (κ δ : ZFSet.{u}) := indices κ ∩ δ
def above (κ δ : ZFSet.{u}) := ZFSet.sep (fun ξ => ξ ∉ δ) (indices κ)

/-- One factor, with ordinary untagged graph entries. -/
def factor (ξ : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun f => f.toSet.Finite ∧ ∀ n a b,
    ZFSet.pair n a ∈ f → ZFSet.pair n b ∈ f → a = b)
    (ZFSet.prod ZFSet.omega ξ).powerset

def entry (ξ n a : ZFSet.{u}) := ZFSet.pair ξ (ZFSet.pair n a)

def condition (I p : ZFSet.{u}) : Prop :=
  p.toSet.Finite ∧
  (∀ z ∈ p, ∃ ξ ∈ I, ∃ n ∈ ZFSet.omega, ∃ a ∈ ξ, z = entry ξ n a) ∧
  ∀ ξ n a b, entry ξ n a ∈ p → entry ξ n b ∈ p → a = b

/-- Finite union of the tagged finite graphs at the supported coordinates.
The empty union represents all coordinates empty, even for I = ∅. -/
def product (I : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (condition I)
    (ZFSet.prod I (ZFSet.prod ZFSet.omega I.sUnion)).powerset

def full (κ : ZFSet.{u}) := product (indices κ)
def initial (κ δ : ZFSet.{u}) := product (below κ δ)
def tail (κ δ : ZFSet.{u}) := product (above κ δ)

/-- Order graph for any of the carriers, including an untagged factor.
The stronger condition occurs first in the ordered pair. -/
def order (P : ZFSet.{u}) := ZFSet.pairSep (fun q p => p ⊆ q) P P
def top : ZFSet.{u} := ∅

def project (I p : ZFSet.{u}) :=
  ZFSet.sep (fun z => ∃ ξ ∈ I, ∃ t, z = ZFSet.pair ξ t) p

def coordinate (ξ p : ZFSet.{u}) :=
  ZFSet.sep (fun t => ZFSet.pair ξ t ∈ p) (ZFSet.prod ZFSet.omega ξ)

def tag (ξ f : ZFSet.{u}) := ZFSet.prod {ξ} f

/-- Join disjoint subproducts. For a single factor use tag before joining. -/
def combine (p q : ZFSet.{u}) := p ∪ q

def splitAtCut (κ δ p : ZFSet.{u}) :=
  ZFSet.pair (project (below κ δ) p) (project (above κ δ) p)

namespace Expected
def hypothesis := Set ZFSet.{u} → ZFSet.{u} → Prop
def predicate := ZFSet.{u} → ZFSet.{u} → Prop
def constant := ZFSet.{u}
def unary := ZFSet.{u} → ZFSet.{u}
def binary := ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
def ternary := ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}
def productOrder : Prop := ∀ I : ZFSet.{u},
  Core.Forcing.isForcing ForceData.Vmem (product I) (order (product I)) top
def factorOrder : Prop := ∀ ξ : ZFSet.{u},
  Core.Forcing.isForcing ForceData.Vmem (factor ξ) (order (factor ξ)) top
def recover : Prop := ∀ (κ δ p : ZFSet.{u}), p ∈ full κ →
  combine (project (below κ δ) p) (project (above κ δ) p) = p
end Expected
end PC2D1.FND06.CollapseOrder
