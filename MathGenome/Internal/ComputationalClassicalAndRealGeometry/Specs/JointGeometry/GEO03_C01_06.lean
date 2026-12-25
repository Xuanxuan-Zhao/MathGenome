import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

namespace JointGeometry.Specs.GEO03

open scoped EuclideanGeometry

/-- Congruence of labelled simplices in equal finite ambient dimension. -/
def SimplexCongruenceIff : Prop :=
  ∀ {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ} (p : Affine.Simplex ℝ P n) (q : Affine.Simplex ℝ Q n),
    Module.finrank ℝ V = Module.finrank ℝ W →
    ((∃ e : P ≃ᵃⁱ[ℝ] Q, ∀ i, e (p.points i) = q.points i) ↔
      ∀ i j, dist (p.points i) (p.points j) = dist (q.points i) (q.points j))

/-- Similarity of labelled simplices with a positive target-to-source length ratio. -/
def SimplexSimilarityIff : Prop :=
  ∀ {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ} (p : Affine.Simplex ℝ P n) (q : Affine.Simplex ℝ Q n),
    Module.finrank ℝ V = Module.finrank ℝ W →
    ((∃ s : ℝ, 0 < s ∧ ∃ (o : Q) (e : P ≃ᵃⁱ[ℝ] Q),
      ∀ i, AffineMap.homothety o s (e (p.points i)) = q.points i) ↔
      ∃ s : ℝ, 0 < s ∧
        ∀ i j, dist (q.points i) (q.points j) = s * dist (p.points i) (p.points j))

/-- The side–side–side criterion for noncollinear plane triangles. -/
def TriangleSSS : Prop :=
  ∀ {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {a b c : P} {a' b' c' : Q},
    Module.finrank ℝ V = 2 → Module.finrank ℝ W = 2 →
    ¬ Collinear ℝ ({a, b, c} : Set P) → ¬ Collinear ℝ ({a', b', c'} : Set Q) →
    ((∃ e : P ≃ᵃⁱ[ℝ] Q, e a = a' ∧ e b = b' ∧ e c = c') ↔
      dist a b = dist a' b' ∧ dist b c = dist b' c' ∧ dist c a = dist c' a')

/-- The side–angle–side congruence rule with the angle at the shared vertex. -/
def TriangleSAS : Prop :=
  ∀ {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {a b c : P} {a' b' c' : Q},
    Module.finrank ℝ V = 2 → Module.finrank ℝ W = 2 →
    ¬ Collinear ℝ ({a, b, c} : Set P) → ¬ Collinear ℝ ({a', b', c'} : Set Q) →
    dist a b = dist a' b' → dist b c = dist b' c' → ∠ a b c = ∠ a' b' c' →
    ∃ e : P ≃ᵃⁱ[ℝ] Q, e a = a' ∧ e b = b' ∧ e c = c'

/-- Any two equal corresponding angles give an ambient isometry followed by a positive
dilation taking one labelled plane triangle to the other. -/
def TriangleAA : Prop :=
  ∀ {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {a b c : P} {a' b' c' : Q},
    Module.finrank ℝ V = 2 → Module.finrank ℝ W = 2 →
    ¬ Collinear ℝ ({a, b, c} : Set P) → ¬ Collinear ℝ ({a', b', c'} : Set Q) →
    ((∠ a b c = ∠ a' b' c' ∧ ∠ b c a = ∠ b' c' a') ∨
      (∠ b c a = ∠ b' c' a' ∧ ∠ c a b = ∠ c' a' b') ∨
      (∠ c a b = ∠ c' a' b' ∧ ∠ a b c = ∠ a' b' c')) →
    ∃ (s : ℝ), 0 < s ∧ ∃ (o : Q) (e : P ≃ᵃⁱ[ℝ] Q),
      AffineMap.homothety o s (e a) = a' ∧
      AffineMap.homothety o s (e b) = b' ∧
      AffineMap.homothety o s (e c) = c'

end JointGeometry.Specs.GEO03
