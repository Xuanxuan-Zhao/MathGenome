import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RealConics

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

def FocusDirectrixLocusType :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], P → AffineSubspace ℝ P → ℝ → Set P

def focusDirectrixLocus (F : P) (L : AffineSubspace ℝ P) (e : ℝ) : Set P :=
  {X | dist X F = e * Metric.infDist X (L : Set P)}

def FocusDirectrixClassification : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], Module.finrank ℝ V = 2 →
    ∀ (F : P) (L : AffineSubspace ℝ P) (e : ℝ),
      (L : Set P).Nonempty → Module.finrank ℝ L.direction = 1 → F ∉ L → 0 < e →
      (e < 1 → IsEllipse (focusDirectrixLocus F L e)) ∧
      (e = 1 → IsParabola (focusDirectrixLocus F L e)) ∧
      (1 < e → IsHyperbola (focusDirectrixLocus F L e))

def EllipseFocusDirectrix : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (chart : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ),
    0 < b → b < a →
    ∃ (F : P) (L : AffineSubspace ℝ P) (e : ℝ),
      (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 ∧ F ∉ L ∧
      0 < e ∧ e < 1 ∧ ellipseBoundary chart a b = focusDirectrixLocus F L e

def ParabolaFocusDirectrix : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (chart : P ≃ᵃⁱ[ℝ] E₂) (p : ℝ),
    0 < p →
    ∃ (F : P) (L : AffineSubspace ℝ P),
      (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 ∧ F ∉ L ∧
      parabolaLocus chart p = focusDirectrixLocus F L 1

def HyperbolaFocusDirectrix : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (chart : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ),
    0 < a → 0 < b →
    ∃ (F : P) (L : AffineSubspace ℝ P) (e : ℝ),
      (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 ∧ F ∉ L ∧
      1 < e ∧ hyperbolaLocus chart a b = focusDirectrixLocus F L e

def CircleAndZeroEccentricity : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (chart : P ≃ᵃⁱ[ℝ] E₂) (c F : P)
    (L : AffineSubspace ℝ P) (r : ℝ), 0 < r →
    ellipseBoundary chart r r = Metric.sphere (chart.symm 0) r ∧
    Metric.sphere c r = {X | dist X c = r} ∧
    focusDirectrixLocus F L 0 = {F}

def CircleNotFocusDirectrix : Prop :=
  ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P], Module.finrank ℝ V = 2 →
    ∀ (c F : P) (L : AffineSubspace ℝ P) (r e : ℝ),
      (L : Set P).Nonempty → Module.finrank ℝ L.direction = 1 → F ∉ L →
      0 < r → 0 < e → Metric.sphere c r ≠ focusDirectrixLocus F L e

end JointGeometry.Specs.GEO03
