import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Geometry.Convex.Cone.Pointed

noncomputable section
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

def affineDirection {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) : Submodule ℝ V :=
  (affineSpan ℝ S).direction

/-- Affine dimension for nonempty sets in finite dimension.
The rank convention also returns zero on the empty set. -/
def affineDim {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ S).direction

def polarCone {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V) : Set V :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

def dualCone {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V) : Set V :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≥ 0}

def diamondPolar {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V) : Set V :=
  {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 1}

namespace GHullsSpec

def affineDirectionType := ∀ {V : Type u} [AddCommGroup V] [Module ℝ V], Set V → Submodule ℝ V
def affineDirectionValue : affineDirectionType :=
  fun {_V} _ _ S => (affineSpan ℝ S).direction

def affineDimType := ∀ {V : Type u} [AddCommGroup V] [Module ℝ V], Set V → ℕ
def affineDimValue : affineDimType :=
  fun {_V} _ _ S => Module.finrank ℝ (affineSpan ℝ S).direction

def polarConeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set V → Set V
def polarConeValue : polarConeType :=
  fun {_V} _ _ S => {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 0}

def dualConeType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set V → Set V
def dualConeValue : dualConeType :=
  fun {_V} _ _ S => {u | ∀ x ∈ S, ⟪u, x⟫ ≥ 0}

def diamondPolarType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set V → Set V
def diamondPolarValue : diamondPolarType :=
  fun {_V} _ _ S => {u | ∀ x ∈ S, ⟪u, x⟫ ≤ 1}

def affineHull_description : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) (x : V), x ∈ affineSpan ℝ S ↔
    ∃ (t : Finset V) (w : V → ℝ), (↑t : Set V) ⊆ S ∧
      (∑ y ∈ t, w y) = 1 ∧ (∑ y ∈ t, w y • y) = x

def convexHull_description : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) (x : V), x ∈ convexHull ℝ S ↔
    ∃ (t : Finset V) (w : V → ℝ), (↑t : Set V) ⊆ S ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ (∑ y ∈ t, w y) = 1 ∧ (∑ y ∈ t, w y • y) = x

def conicHull_description : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V) (x : V), x ∈ PointedCone.hull ℝ S ↔
    ∃ (t : Finset V) (w : V → ℝ), (↑t : Set V) ⊆ S ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ (∑ y ∈ t, w y • y) = x

def empty_hulls : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V],
    (affineSpan ℝ (∅ : Set V) : Set V) = ∅ ∧ convexHull ℝ (∅ : Set V) = ∅ ∧
    (PointedCone.hull ℝ (∅ : Set V) : Set V) = {0}

def zero_mem_conicHull : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (S : Set V), (0 : V) ∈ PointedCone.hull ℝ S

def relativeInterior_eq : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] (S : Set V),
    intrinsicInterior ℝ S = (Subtype.val : affineSpan ℝ S → V) ''
      interior ((Subtype.val : affineSpan ℝ S → V) ⁻¹' S)

end GHullsSpec
end A056.Geometry
