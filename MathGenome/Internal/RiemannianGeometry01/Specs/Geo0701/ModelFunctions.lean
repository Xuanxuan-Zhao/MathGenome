import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConstantCurvaturePolar
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PolarDensityComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PolarVolumeIntegration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Specs.Geo0701.ModelFunctions

def sType : Type := ℝ → ℝ → ℝ

def sValue : sType := P202.ConstantCurvaturePolarData.s

def companionType : Type := ℝ → ℝ → ℝ

def companionValue : companionType := P202.ConstantCurvaturePolarData.c

def bType : Type := ℝ → ℝ≥0∞

def bValue : bType := P202.PolarIntegrationData.rho

def comparisonIntervalType : Type := ℝ → Set ℝ

def comparisonIntervalValue : comparisonIntervalType :=
  P202.PolarComparisonData.comparisonInterval

def comparisonCotangentType : Type := ℝ → ℝ → ℝ

/-- The quotient represents the comparison cotangent on the comparison interval. -/
def comparisonCotangentValue : comparisonCotangentType :=
  fun k t => P202.ConstantCurvaturePolarData.c k t / P202.ConstantCurvaturePolarData.s k t

def mType : Type := ℝ → ℝ → ℝ

def mValue : mType :=
  fun k t => ∫ u in (0 : ℝ)..t, P202.ConstantCurvaturePolarData.s k u

def mem_comparisonIntervalType : Prop :=
  ∀ k t : ℝ, t ∈ P202.PolarComparisonData.comparisonInterval k ↔
    0 < t ∧ ENNReal.ofReal t < P202.PolarIntegrationData.rho k

end Specs.Geo0701.ModelFunctions
