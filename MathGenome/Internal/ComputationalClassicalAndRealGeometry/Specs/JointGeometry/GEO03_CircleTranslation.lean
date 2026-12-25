import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Frame
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

open Filter MeasureTheory
open scoped Topology ContDiff

namespace JointGeometry.CircleTranslationSpec

abbrev Line := Projectivization ℝ (Fin 2 → ℝ)

/-- The two affine charts, with coordinates `[1:x]` and `[x:1]`. -/
noncomputable def chart : Bool → ℝ → Line
  | false, x => FrameSpec.linePoint (some x)
  | true, x => Projectivization.mk ℝ ![x, 1] (by
      intro h
      exact one_ne_zero (congrFun h (1 : Fin 2)))

/-- Two positive smooth coefficients of the same unsigned line element. -/
structure Density where
  coeff : Bool → ℝ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (coeff i)
  positive : ∀ i x, 0 < coeff i x
  overlap : ∀ x : ℝ, x ≠ 0 → coeff false x = coeff true x⁻¹ / x ^ 2

/-- A chartwise smooth map with pullback equal to the original density. -/
def Preserves (d : Density) (T : Line → Line) : Prop :=
  ∀ i x, ∃ (j : Bool) (g : ℝ → ℝ), ContDiffAt ℝ ∞ g x ∧
    (∀ᶠ y in 𝓝 x, T (chart i y) = chart j (g y)) ∧
    d.coeff j (g x) * |deriv g x| = d.coeff i x

/-- The angular parametrization, with increasing angle measured from `[1:0]`. -/
noncomputable def angle (t : ℝ) : Line :=
  Projectivization.mk ℝ ![Real.cos t, Real.sin t] (by
    intro h
    have h₀ : Real.cos t = 0 := congrFun h (0 : Fin 2)
    have h₁ : Real.sin t = 0 := congrFun h (1 : Fin 2)
    simpa [h₀, h₁] using Real.sin_sq_add_cos_sq t)

/-- Pullback of the density along the angular parametrization. -/
noncomputable def angularDensity (d : Density) (t : ℝ) : ℝ :=
  if Real.cos t ≠ 0 then d.coeff false (Real.sin t / Real.cos t) / Real.cos t ^ 2
  else d.coeff true (Real.cos t / Real.sin t) / Real.sin t ^ 2

noncomputable def arclength (d : Density) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, angularDensity d u

def circleTranslation : Prop :=
  ∀ (d : Density) (T : Line → Line), Function.Bijective T → Preserves d T →
    (∀ p, T p ≠ p) →
    let L := arclength d Real.pi
    0 < L ∧ ∃ (r : Line ≃ AddCircle L) (a : AddCircle L),
      (∀ t : ℝ, r (angle t) = (arclength d t : AddCircle L)) ∧
      ∀ p, r (T p) = r p + a

end JointGeometry.CircleTranslationSpec
