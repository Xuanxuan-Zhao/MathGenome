import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The affine clauses of GEO03-C06-02. The linear clauses are specified in
`Specs.JointGeometry.GEO03_C06_02_Linear`. -/

open Submodule

namespace JointGeometry.Specs.GEO03

section

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]

set_option linter.checkUnivs false in
/-- The type of the predicate recognizing affine hyperplane reflections. -/
def IsAffineHyperplaneReflectionType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P],
    (P ≃ᵃⁱ[ℝ] P) → Prop

/-- Reflection in a nonempty affine hyperplane, specified by its nonzero normal. -/
def IsAffineHyperplaneReflection (r : P ≃ᵃⁱ[ℝ] P) : Prop :=
  ∃ (s : AffineSubspace ℝ P) (hs : Nonempty s) (v : V),
    v ≠ 0 ∧ s.direction = (ℝ ∙ v)ᗮ ∧
      (letI : Nonempty s := hs; r = EuclideanGeometry.reflection s)

end

/-- A nonempty affine reflection subspace is a hyperplane exactly in codimension one. -/
def IsAffineHyperplaneReflectionIffCodimOne : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (r : P ≃ᵃⁱ[ℝ] P),
    IsAffineHyperplaneReflection r ↔
      ∃ (s : AffineSubspace ℝ P) (hs : Nonempty s),
        Module.finrank ℝ s.direction + 1 = Module.finrank ℝ V ∧
          (letI : Nonempty s := hs; r = EuclideanGeometry.reflection s)

/-- Every affine isometry is a product of at most `finrank ℝ V + 1` hyperplane reflections. -/
def AffineReflectionGeneration : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (f : P ≃ᵃⁱ[ℝ] P),
    ∃ reflections : List (P ≃ᵃⁱ[ℝ] P),
      reflections.length ≤ Module.finrank ℝ V + 1 ∧
      (∀ r ∈ reflections, IsAffineHyperplaneReflection r) ∧ f = reflections.prod

/-- The bound improves to the dimension when the isometry has a fixed point. -/
def AffineReflectionGenerationOfFixedPoint : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (f : P ≃ᵃⁱ[ℝ] P), (∃ p, f p = p) →
    ∃ reflections : List (P ≃ᵃⁱ[ℝ] P),
      reflections.length ≤ Module.finrank ℝ V ∧
      (∀ r ∈ reflections, IsAffineHyperplaneReflection r) ∧ f = reflections.prod

/-- Every distance-preserving self-map has an affine isometric equivalence
with the same pointwise action, including in dimension zero. -/
def IsometryHasAffineEquiv : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (f : P → P), Isometry f → ∃ e : P ≃ᵃⁱ[ℝ] P, ∀ p, e p = f p

/-- The determinant of the linear part of every decomposition specifies its parity. -/
def DetAffineReflectionDecomposition : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (f : P ≃ᵃⁱ[ℝ] P) (reflections : List (P ≃ᵃⁱ[ℝ] P)),
    (∀ r ∈ reflections, IsAffineHyperplaneReflection r) → f = reflections.prod →
    LinearMap.det f.linearIsometryEquiv.toLinearMap = (-1 : ℝ) ^ reflections.length

end JointGeometry.Specs.GEO03
