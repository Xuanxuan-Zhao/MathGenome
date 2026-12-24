import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

noncomputable section

open Function
open scoped ENNReal

namespace Specs.YeChenExp.MHorizontal

abbrev leftHalfPlane_type := Set ℂ

/-- The open left half-plane. -/
def leftHalfPlane : leftHalfPlane_type := {z | z.re < 0}

abbrev horizontalStretch_type := ℝ → ℝ → ℂ → ℂ

/-- Stretch horizontally by the factor `N` about the line `Re z = h`. -/
def horizontalStretch : horizontalStretch_type :=
  fun h N w => ((h + N * (w.re - h) : ℝ) : ℂ) + Complex.I * (w.im : ℂ)

def horizontalStretch_coordinates_type : Prop :=
  ∀ (h N : ℝ) (w : ℂ), (horizontalStretch h N w).re = h + N * (w.re - h) ∧
    (horizontalStretch h N w).im = w.im

def horizontalStretch_fixed_type : Prop :=
  ∀ (h N : ℝ) (w : ℂ), w.re = h → horizontalStretch h N w = w

abbrev horizontalChartDomain_type := ℝ≥0∞ → Set ℂ

/-- Hyperbolic ball of curvature −1 in the left half-plane, centered at −1. -/
def horizontalChartDomain : horizontalChartDomain_type :=
  Geometry.hyperbolicBall leftHalfPlane (-1)

abbrev HorizontalChart_type := Exp.Parameter → ℂ → Type

/-- A marked univalent lift of the affine half-plane coordinate. The depth
`h - Re (f^[k] x)` is signed at an individual index. -/
structure HorizontalChart (c : Exp.Parameter) (x : ℂ) where
  k : ℕ
  h : ℝ
  S : ℝ≥0∞
  P : ℂ → ℂ
  radius_pos : 0 < S
  univalent : Base.UnivalentOn (horizontalChartDomain S) P
  mark : P (-1) = x
  lift_eq : ∀ ζ ∈ horizontalChartDomain S,
    (Exp.f c)^[k] (P ζ) =
      (h : ℂ) + ((h - ((Exp.f c)^[k] x).re : ℝ) : ℂ) * ζ +
        Complex.I * (((Exp.f c)^[k] x).im : ℂ)

abbrev HorizontalChart_value : HorizontalChart_type := HorizontalChart

abbrev HorizontalChart.w_type := ∀ {c : Exp.Parameter} {x : ℂ}, HorizontalChart c x → ℂ

def HorizontalChart.w {c : Exp.Parameter} {x : ℂ} (A : HorizontalChart c x) : ℂ :=
  (Exp.f c)^[A.k] x

abbrev HorizontalChart.B_type := ∀ {c : Exp.Parameter} {x : ℂ}, HorizontalChart c x → ℝ

def HorizontalChart.B {c : Exp.Parameter} {x : ℂ} (A : HorizontalChart c x) : ℝ :=
  A.h - A.w.re

def horizontalChartDomain_neg_mem_type : Prop :=
  ∀ (S : ℝ≥0∞) (N : ℝ), 1 ≤ N → ENNReal.ofReal (Real.log N) < S →
    -(N : ℂ) ∈ horizontalChartDomain S

def HorizontalChart.stretch_lift_type : Prop :=
  ∀ {c : Exp.Parameter} {x : ℂ} (A : HorizontalChart c x) (N : ℝ),
    1 < N → ENNReal.ofReal (Real.log N) < A.S →
    -(N : ℂ) ∈ horizontalChartDomain A.S ∧
      (Exp.f c)^[A.k] (A.P (-(N : ℂ))) = horizontalStretch A.h N A.w

end Specs.YeChenExp.MHorizontal
