import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Prod

noncomputable section
open scoped Classical

namespace A056

/-- A line is determined by its point set, with no choice of equation or orientation. -/
abbrev PlanarLine : Type := {l : AffineSubspace ℝ (E 2) // Module.finrank ℝ l.direction = 1}

/-- Count incident pairs, including every line through a multiple crossing. -/
def incidenceCount : Finset (E 2) → Finset PlanarLine → ℕ := fun P L =>
  ((P ×ˢ L).filter fun q => q.1 ∈ q.2.val).card

/-- Points common to at least two distinct lines. -/
def arrangementVertices : Finset PlanarLine → Set (E 2) := fun L =>
  {x | ∃ l ∈ L, ∃ k ∈ L, l ≠ k ∧ x ∈ l.val ∧ x ∈ k.val}

/-- Components after cutting each line at the vertices, including rays and uncut lines. -/
def arrangementEdges : Finset PlanarLine → Set (Set (E 2)) := fun L =>
  ⋃ l ∈ L, let s := (l.val : Set (E 2)) \ arrangementVertices L
           connectedComponentIn s '' s

/-- Components of the complement of all lines. -/
def arrangementRegions : Finset PlanarLine → Set (Set (E 2)) := fun L =>
  let s := (⋃ l ∈ L, (l.val : Set (E 2)))ᶜ
  connectedComponentIn s '' s

namespace GLinesSpec

def PlanarLineType := Type
def PlanarLineValue : PlanarLineType := {l : AffineSubspace ℝ (E 2) // Module.finrank ℝ l.direction = 1}

def incidenceCountType := Finset (E 2) → Finset PlanarLine → ℕ
def incidenceCountValue : incidenceCountType := fun P L =>
  ((P ×ˢ L).filter fun q => q.1 ∈ q.2.val).card

def arrangementVerticesType := Finset PlanarLine → Set (E 2)
def arrangementVerticesValue : arrangementVerticesType := fun L =>
  {x | ∃ l ∈ L, ∃ k ∈ L, l ≠ k ∧ x ∈ l.val ∧ x ∈ k.val}

def arrangementEdgesType := Finset PlanarLine → Set (Set (E 2))
def arrangementEdgesValue : arrangementEdgesType := fun L =>
  ⋃ l ∈ L, let s := (l.val : Set (E 2)) \ arrangementVertices L
           connectedComponentIn s '' s

def arrangementRegionsType := Finset PlanarLine → Set (Set (E 2))
def arrangementRegionsValue : arrangementRegionsType := fun L =>
  let s := (⋃ l ∈ L, (l.val : Set (E 2)))ᶜ
  connectedComponentIn s '' s

end GLinesSpec
end A056
