import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDrawing
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
universe u
open Specs.FiniteCombinatorics.Graph.Plane.Foundations
open scoped Classical
namespace A056.PlaneDrawing

variable {V : Type u} [Finite V] {G : SimpleGraph V}

def liftEdge (G : SimpleGraph V) (S : Set V) :
    (G.induce S).edgeSet ↪ G.edgeSet :=
  (SimpleGraph.Embedding.induce (G := G) S).mapEdgeSet

def restrict (D : PlaneDrawing G) (S : Set V) : PlaneDrawing (G.induce S) where
  point v := D.point v
  point_injective := D.point_injective.comp Subtype.val_injective
  edge e := D.edge (liftEdge G S e)
  edge_arc a b h := D.edge_arc a b h

def retained (r : V → Bool) : Set V := {v | r v = true}

def weight {W : Type u} [Fintype W] (p : ℝ) (r : W → Bool) : ℝ :=
  ∏ v, if r v then p else 1 - p

namespace SampleSpec
def crossings_finite : Prop := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}
  (D : PlaneDrawing G), D.Good → D.crossings.Finite

def good_restrict : Prop := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}
  (D : PlaneDrawing G), D.Good → ∀ S : Set V, (D.restrict S).Good

def edge_survival : Prop := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}
  (S : Set V) (e : G.edgeSet), e ∈ Set.range (liftEdge G S) ↔ ↑e.val.toFinset ⊆ S

def crossing_survival : Prop := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}
  (D : PlaneDrawing G), D.Good → ∀ (e f : G.edgeSet), e ≠ f →
  ∀ x ∈ D.edgeInterior e ∩ D.edgeInterior f,
  (e.val.toFinset ∪ f.val.toFinset).card = 4 ∧
  ∀ S : Set V, x ∈ (D.restrict S).crossings ↔ ↑(e.val.toFinset ∪ f.val.toFinset : Finset V) ⊆ S

def sampling : Prop := ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}
  (D : PlaneDrawing G), D.Good → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
  (∀ r : V → Bool, 0 ≤ weight p r) ∧
  (∑ r : V → Bool, weight p r) = 1 ∧
  (∀ T : Finset V, (∑ r : V → Bool, if ↑T ⊆ retained r then weight p r else 0) = p ^ T.card) ∧
  (∑ r : V → Bool, weight p r * (Nat.card ↥(retained r) : ℝ)) = p * Nat.card V ∧
  (∑ r : V → Bool, weight p r * (Nat.card (G.induce (retained r)).edgeSet : ℝ)) =
    p^2 * Nat.card G.edgeSet ∧
  (∑ r : V → Bool, weight p r * ((D.restrict (retained r)).crossingCount : ℝ)) =
    p^4 * D.crossingCount
end SampleSpec
end A056.PlaneDrawing
