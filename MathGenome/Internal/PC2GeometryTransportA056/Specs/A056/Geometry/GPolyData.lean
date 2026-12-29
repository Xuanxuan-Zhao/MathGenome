import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls
import Mathlib.Analysis.Convex.Extreme

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry

def rowPolyhedron {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) : Set V :=
  {x | ∀ i, ⟪a i, x⟫ ≤ b i}

def IsPolyhedron {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a : ι → V) (b : ι → ℝ), P = rowPolyhedron a b

def IsPolytope {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Prop :=
  IsPolyhedron P ∧ Bornology.IsBounded P

def IsFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P F : Set V) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ P F

def IsEdge {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P F : Set V) : Prop :=
  IsFace P F ∧ F.Nonempty ∧ affineDim F = 1

def IsFacet {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P F : Set V) : Prop :=
  IsFace P F ∧ F.Nonempty ∧ F ≠ P ∧ affineDim F + 1 = affineDim P

def activeIndices {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) (x : V) : Set ι :=
  {i | ⟪a i, x⟫ = b i}

def exposedFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) (u : V) : Set V :=
  {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

def recessionCone {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Set V :=
  {v | ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ P}

def lineality {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Set V :=
  recessionCone P ∩ -(recessionCone P)

def tangentCone {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) (x : V) : Set V :=
  {v | ∃ (y : ℕ → V) (t : ℕ → ℝ), (∀ k, y k ∈ P) ∧ (∀ k, 0 < t k) ∧
    Antitone t ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun k => (t k)⁻¹ • (y k - x)) atTop (𝓝 v)}

def normalCone {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) (x : V) : Set V :=
  {u | ∀ y ∈ P, ⟪u, y - x⟫ ≤ 0}

/-- Underlying support of an AN-18-02 generator, before orientation. -/
def IsGeneratorSupport {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ) (P : Set V) : Prop :=
  (∃ S : Set V, S.Finite ∧ S.Nonempty ∧ P = convexHull ℝ S) ∧ affineDim P = m

namespace GPolyDataSpec

def rowPolyhedronType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Finite ι] (_a : ι → V) (_b : ι → ℝ), Set V
def rowPolyhedronValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) : Set V :=
  {x | ∀ i, ⟪a i, x⟫ ≤ b i}

def IsPolyhedronType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P : Set V), Prop
def IsPolyhedronValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (a : ι → V) (b : ι → ℝ), P = rowPolyhedron a b

def IsPolytopeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P : Set V), Prop
def IsPolytopeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Prop :=
  IsPolyhedron P ∧ Bornology.IsBounded P

def IsFaceType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P _F : Set V), Prop
def IsFaceValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P F : Set V) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ P F

def IsEdgeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P _F : Set V), Prop
def IsEdgeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P F : Set V) : Prop :=
  IsFace P F ∧ F.Nonempty ∧ affineDim F = 1

def IsFacetType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P _F : Set V), Prop
def IsFacetValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P F : Set V) : Prop :=
  IsFace P F ∧ F.Nonempty ∧ F ≠ P ∧ affineDim F + 1 = affineDim P

def activeIndicesType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Finite ι] (_a : ι → V) (_b : ι → ℝ) (_x : V), Set ι
def activeIndicesValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) (x : V) : Set ι :=
  {i | ⟪a i, x⟫ = b i}

def exposedFaceType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P : Set V) (_u : V), Set V
def exposedFaceValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) (u : V) : Set V :=
  {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

def recessionConeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P : Set V), Set V
def recessionConeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Set V :=
  {v | ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → x + t • v ∈ P}

def linealityType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P : Set V), Set V
def linealityValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Set V :=
  recessionCone P ∩ -(recessionCone P)

def tangentConeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P : Set V) (_x : V), Set V
def tangentConeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) (x : V) : Set V :=
  {v | ∃ (y : ℕ → V) (t : ℕ → ℝ), (∀ k, y k ∈ P) ∧ (∀ k, 0 < t k) ∧
    Antitone t ∧ Tendsto t atTop (𝓝 0) ∧
    Tendsto (fun k => (t k)⁻¹ • (y k - x)) atTop (𝓝 v)}

def normalConeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_P : Set V) (_x : V), Set V
def normalConeValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) (x : V) : Set V :=
  {u | ∀ y ∈ P, ⟪u, y - x⟫ ≤ 0}

def IsGeneratorSupportType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_m : ℕ) (_P : Set V), Prop
def IsGeneratorSupportValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ) (P : Set V) : Prop :=
  (∃ S : Set V, S.Finite ∧ S.Nonempty ∧ P = convexHull ℝ S) ∧ affineDim P = m

def isFace_empty : Prop := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V), IsFace P ∅

def isFace_self : Prop := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Set V}, Convex ℝ P → IsFace P P

def isFace_singleton : Prop := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) (x : V), IsFace P {x} ↔ x ∈ P.extremePoints ℝ

def opposite_rows_iff : Prop := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a x : V) (b : ℝ), (⟪a, x⟫ ≤ b ∧ ⟪-a, x⟫ ≤ -b) ↔ ⟪a, x⟫ = b

end GPolyDataSpec
end A056.Geometry
