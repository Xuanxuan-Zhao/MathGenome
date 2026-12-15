import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels

set_option autoImplicit false

open Set
open scoped ENNReal

namespace Specs.Geo05.KAngles

open Specs.Geo05.KModels

/-- The opposite side increases strictly with the included angle for positive short legs. -/
def oppositeLengthStrictMonoType : Prop :=
  ∀ {k a b : ℝ}, 0 < a → 0 < b →
    ENNReal.ofReal a < DValue k → ENNReal.ofReal b < DValue k →
    StrictMonoOn (oppositeLengthValue k a b) (Icc 0 Real.pi)

/-- Endpoint values of the opposite side, including spherical folding at the antipode. -/
def oppositeLengthEndpointsType : Prop :=
  ∀ {k a b : ℝ}, 0 < a → 0 < b →
    ENNReal.ofReal a < DValue k → ENNReal.ofReal b < DValue k →
    oppositeLengthValue k a b 0 = |a - b| ∧
    oppositeLengthValue k a b Real.pi =
      (if 0 < k then min (a + b) (2 * (DValue k).toReal - a - b) else a + b)

/-- The opposite side attains every length between the two endpoint values. -/
def oppositeLengthRangeType : Prop :=
  ∀ {k a b : ℝ}, 0 < a → 0 < b →
    ENNReal.ofReal a < DValue k → ENNReal.ofReal b < DValue k →
    oppositeLengthValue k a b '' Icc 0 Real.pi =
      Icc |a - b| (if 0 < k then min (a + b) (2 * (DValue k).toReal - a - b) else a + b)

def sidesLtDType : Prop :=
  ∀ {k a b c : ℝ}, admissibleLengthsValue k a b c →
    ENNReal.ofReal a < DValue k ∧ ENNReal.ofReal b < DValue k ∧
      ENNReal.ofReal c < DValue k

def angleCosineMemType : Prop :=
  ∀ {k a b c : ℝ}, angleDefinedValue k a b c → angleCosineValue k a b c ∈ Icc (-1) 1

def comparisonAngleMemType : Prop :=
  ∀ {k a b c : ℝ}, angleDefinedValue k a b c →
    comparisonAngleValue k a b c ∈ Icc 0 Real.pi

def cosComparisonAngleType : Prop :=
  ∀ {k a b c : ℝ}, angleDefinedValue k a b c →
    Real.cos (comparisonAngleValue k a b c) = angleCosineValue k a b c

def oppositeLengthComparisonAngleType : Prop :=
  ∀ {k a b c : ℝ}, angleDefinedValue k a b c →
    oppositeLengthValue k a b (comparisonAngleValue k a b c) = c

def comparisonAngleOppositeLengthType : Prop :=
  ∀ {k a b θ : ℝ}, θ ∈ Icc 0 Real.pi →
    angleDefinedValue k a b (oppositeLengthValue k a b θ) →
    comparisonAngleValue k a b (oppositeLengthValue k a b θ) = θ

def comparisonAngleSelfType : Prop :=
  ∀ {k a : ℝ}, 0 < a → ENNReal.ofReal a < DValue k →
    comparisonAngleValue k a a 0 = 0

/-- Joint continuity in the two legs and opposite length at fixed curvature. -/
def continuousOnComparisonAngleType : Prop :=
  ∀ k : ℝ,
    ContinuousOn (fun x : ℝ × ℝ × ℝ => comparisonAngleValue k x.1 x.2.1 x.2.2)
      {x | angleDefinedValue k x.1 x.2.1 x.2.2}

def comparisonAngleMonotoneType : Prop :=
  ∀ k a b : ℝ,
    MonotoneOn (comparisonAngleValue k a b) {c | angleDefinedValue k a b c}

/-- The flat side-point polynomial evaluates the cosine law at the scaled legs. -/
def flatPolynomialType : Prop :=
  ∀ {a b c : ℝ}, angleDefinedValue 0 a b c →
    ∀ u v : ℝ,
      (u * a) ^ 2 + (v * b) ^ 2 -
        2 * (u * a) * (v * b) * Real.cos (comparisonAngleValue 0 a b c) =
      (u ^ 2 - u * v) * a ^ 2 + (v ^ 2 - u * v) * b ^ 2 + u * v * c ^ 2

end Specs.Geo05.KAngles
