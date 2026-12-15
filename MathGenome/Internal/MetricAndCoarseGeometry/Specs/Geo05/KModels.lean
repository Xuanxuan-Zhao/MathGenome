import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelTriangle
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Specs.Geo05.KModels

def DType : Type := ℝ → ℝ≥0∞

/-- The comparison radius of the plane of curvature `k`. -/
def DValue : DType :=
  fun k => if 0 < k then ENNReal.ofReal (Real.pi / Real.sqrt k) else ⊤

def admissibleLengthsType : Type := ℝ → ℝ → ℝ → ℝ → Prop

/-- Two legs and the opposite length, subject to the triangle and perimeter conditions. -/
def admissibleLengthsValue : admissibleLengthsType :=
  Specs.Geo0701.ModelTriangle.AdmissibleLengths

/-- The domain of the comparison angle. A repeated outer point is allowed. -/
def angleDefinedValue : admissibleLengthsType :=
  fun k a b c => admissibleLengthsValue k a b c ∧ 0 < a ∧ 0 < b

def admissibleLengthsIffType : Prop :=
  ∀ k a b c : ℝ, admissibleLengthsValue k a b c ↔
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧
      ENNReal.ofReal (a + b + c) < 2 * DValue k

def hingeFunctionType : Type := ℝ → ℝ → ℝ → ℝ → ℝ

/-- The cosine law solved for the cosine of the included angle.
Its geometric domain is `angleDefinedValue k a b c`. -/
def angleCosineValue : hingeFunctionType := fun k a b c =>
  if k = 0 then (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)
  else if 0 < k then
    let r := Real.sqrt k
    (Real.cos (r * c) - Real.cos (r * a) * Real.cos (r * b)) /
      (Real.sin (r * a) * Real.sin (r * b))
  else
    let r := Real.sqrt (-k)
    (Real.cosh (r * a) * Real.cosh (r * b) - Real.cosh (r * c)) /
      (Real.sinh (r * a) * Real.sinh (r * b))

/-- The model angle in radians on `angleDefinedValue k a b c`.
The real-valued formula is a total extension of that angle. -/
def comparisonAngleValue : hingeFunctionType :=
  fun k a b c => Real.arccos (angleCosineValue k a b c)

/-- The opposite length determined by two radii and an angle in `[0, π]`.
In positive curvature the radii are taken below the comparison radius. -/
def oppositeLengthValue : hingeFunctionType := fun k a b θ =>
  if k = 0 then Real.sqrt (a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ)
  else if 0 < k then
    let r := Real.sqrt k
    Real.arccos (Real.cos (r * a) * Real.cos (r * b) +
      Real.sin (r * a) * Real.sin (r * b) * Real.cos θ) / r
  else
    let r := Real.sqrt (-k)
    Real.arcosh (Real.cosh (r * a) * Real.cosh (r * b) -
      Real.sinh (r * a) * Real.sinh (r * b) * Real.cos θ) / r

def sidePointDistanceType : Type := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- Distance between points at fractions `u` and `v` in `[0, 1]` of
the two legs of an admissible triangle, measured from their common vertex. -/
def sidePointDistanceValue : sidePointDistanceType := fun k a b c u v =>
  if a = 0 then v * b
  else if b = 0 then u * a
  else if k = 0 then
    Real.sqrt ((u ^ 2 - u * v) * a ^ 2 + (v ^ 2 - u * v) * b ^ 2 + u * v * c ^ 2)
  else oppositeLengthValue k (u * a) (v * b) (comparisonAngleValue k a b c)

def sameSideDistanceType : Type := ℝ → ℝ → ℝ → ℝ

/-- Distance on a side of length `a`, with both fractions measured from the same endpoint. -/
def sameSideDistanceValue : sameSideDistanceType := fun a u v => |u - v| * a

end Specs.Geo05.KModels
