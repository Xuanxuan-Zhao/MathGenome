import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section

open scoped RealInnerProductSpace UpperHalfPlane

namespace Geo05.KPlanes

abbrev Flat := EuclideanSpace ℝ (Fin 2)

/-- Orthogonal decomposition of Euclidean three-space into the pole axis and its
two-dimensional orthogonal complement. -/
abbrev Ambient := WithLp 2 (ℝ × Flat)

/-- A unit vector in the transverse plane. -/
abbrev Direction := {v : Flat // ‖v‖ = 1}

/-- The angular model has its own carrier, so it never inherits chord distance. -/
@[ext] structure Spherical (κ : ℝ) where
  point : Ambient
  unit : ‖point‖ = 1

/-- The future sheet of the unit hyperboloid, with the time coordinate first. -/
@[ext] structure Hyperbolic (κ : ℝ) where
  time : ℝ
  space : Flat
  unit : time ^ 2 - ‖space‖ ^ 2 = 1
  future : 0 < time

namespace Spec

def sphericalDistType := (κ : ℝ) → Spherical κ → Spherical κ → ℝ
def hyperbolicDistType := (κ : ℝ) → Hyperbolic κ → Hyperbolic κ → ℝ
def sphericalPolarType := (κ : ℝ) → ℝ → Direction → Spherical κ
def hyperbolicPolarType := (κ : ℝ) → ℝ → Direction → Hyperbolic κ
def sphericalPoleType := (κ : ℝ) → Spherical κ
def hyperbolicPoleType := (κ : ℝ) → Hyperbolic κ
def modelPlaneType := ℝ → Type

def sphericalDist (κ : ℝ) (x y : Spherical κ) : ℝ :=
  Real.arccos ⟪x.point, y.point⟫ / Real.sqrt κ

def lorentz (κ : ℝ) (x y : Hyperbolic κ) : ℝ :=
  x.time * y.time - ⟪x.space, y.space⟫

def hyperbolicDist (κ : ℝ) (x y : Hyperbolic κ) : ℝ :=
  Real.arcosh (lorentz κ x y) / Real.sqrt (-κ)

def sphericalPolar (κ r : ℝ) (u : Direction) : Spherical κ where
  point := WithLp.toLp 2 (Real.cos r, Real.sin r • u.val)
  unit := by
    have h : ‖WithLp.toLp 2 (Real.cos r, Real.sin r • u.val)‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖Real.cos r‖ ^ 2 + ‖Real.sin r • u.val‖ ^ 2 = 1
      simp only [norm_smul, u.property, mul_one, Real.norm_eq_abs, sq_abs]
      linarith [Real.sin_sq_add_cos_sq r]
    nlinarith [norm_nonneg (WithLp.toLp 2 (Real.cos r, Real.sin r • u.val)),
      sq_nonneg (‖WithLp.toLp 2 (Real.cos r, Real.sin r • u.val)‖ - 1)]

def hyperbolicPolar (κ r : ℝ) (u : Direction) : Hyperbolic κ where
  time := Real.cosh r
  space := Real.sinh r • u.val
  unit := by
    simp only [norm_smul, u.property, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.cosh_sq_sub_sinh_sq r
  future := Real.cosh_pos r

def sphericalPole (κ : ℝ) : Spherical κ where
  point := WithLp.toLp 2 (1, 0)
  unit := by simp

def hyperbolicPole (κ : ℝ) : Hyperbolic κ := ⟨1, 0, by simp, one_pos⟩

def modelPlane (κ : ℝ) : Type :=
  if κ = 0 then Flat else if 0 < κ then Spherical κ else Hyperbolic κ

def realizesMetric {α : Type} (d : α → α → ℝ) : Prop :=
  ∃ m : MetricSpace α, m.toDist.dist = d

def sphericalMetric : Prop :=
  ∀ κ : ℝ, 0 < κ → realizesMetric (sphericalDist κ)

def hyperbolicMetric : Prop :=
  ∀ κ : ℝ, κ < 0 → realizesMetric (hyperbolicDist κ)

def sphericalPolarDist : Prop :=
  ∀ (κ r s : ℝ) (u v : Direction),
    sphericalDist κ (sphericalPolar κ r u) (sphericalPolar κ s v) =
      Real.arccos (Real.cos r * Real.cos s + Real.sin r * Real.sin s * ⟪u.val, v.val⟫) /
        Real.sqrt κ

def hyperbolicPolarDist : Prop :=
  ∀ (κ r s : ℝ) (u v : Direction),
    hyperbolicDist κ (hyperbolicPolar κ r u) (hyperbolicPolar κ s v) =
      Real.arcosh (Real.cosh r * Real.cosh s - Real.sinh r * Real.sinh s * ⟪u.val, v.val⟫) /
        Real.sqrt (-κ)

def sphericalPoleDist : Prop :=
  ∀ (κ r : ℝ) (u : Direction), 0 ≤ r → r ≤ Real.pi →
    sphericalDist κ (sphericalPole κ) (sphericalPolar κ r u) = r / Real.sqrt κ

def hyperbolicPoleDist : Prop :=
  ∀ (κ r : ℝ) (u : Direction), 0 ≤ r →
    hyperbolicDist κ (hyperbolicPole κ) (hyperbolicPolar κ r u) = r / Real.sqrt (-κ)

/-- Dilation onto the sphere of radius R, with its round arc distance
`R * arccos (⟪p,q⟫ / R²)`. -/
def sphericalDilation : Prop :=
  ∀ (κ : ℝ), 0 < κ →
    let R := (Real.sqrt κ)⁻¹
    ∃ e : Spherical κ ≃ Metric.sphere (0 : Ambient) R,
      (∀ x, (e x).val = R • x.point) ∧
      ∀ x y, sphericalDist κ x y =
        R * Real.arccos (⟪(e x).val, (e y).val⟫ / R ^ 2)

/-- The unit-curvature upper half-plane with all distances scaled by
`1 / sqrt (-κ)`. -/
def hyperbolicHalfPlane : Prop :=
  ∀ (κ : ℝ), κ < 0 →
    ∃ e : Hyperbolic κ ≃ ℍ,
      ∀ x y, hyperbolicDist κ x y = dist (e x) (e y) / Real.sqrt (-κ)

end Spec
end Geo05.KPlanes
