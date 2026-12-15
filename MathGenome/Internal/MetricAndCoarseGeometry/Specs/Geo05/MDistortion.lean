import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Specs.Geo05.MDistortion

def sType : Type := ℝ → ℝ → ℝ

/-- The normalized radial sine in curvature `k`. -/
def sValue : sType := Specs.Geo0701.ModelFunctions.sValue

def radialFunctionType : Type := ℝ → ℝ → ℝ → ℝ

/-- The radial sine with curvature parameter `K / (N - 1)`, for `1 < N`. -/
def SValue : radialFunctionType := fun K N r => sValue (K / (N - 1)) r

def DType : Type := ℝ → ℝ → ℝ≥0∞

/-- The comparison radius with curvature parameter `K / (N - 1)`. -/
def DValue : DType := fun K N => Specs.Geo05.KModels.DValue (K / (N - 1))

def diameterFormulaType : Prop :=
  ∀ K N : ℝ, 1 < N →
    DValue K N = if 0 < K then ENNReal.ofReal (Real.pi * Real.sqrt ((N - 1) / K)) else ⊤

def tauType : Type := ℝ → ℝ → ℝ → ℝ → ℝ≥0∞

/-- The distortion coefficient at radius `r ≥ 0`, for `1 < N` and `0 < t < 1`.
The value at radius zero is `t`, and the finite cutoff carries the value `∞`. -/
def tauValue : tauType := fun K N t r =>
  if r = 0 then ENNReal.ofReal t
  else if DValue K N ≤ ENNReal.ofReal r then ⊤
  else ENNReal.ofReal (t ^ (1 / N) * (SValue K N (t * r) / SValue K N r) ^ (1 - 1 / N))

/-- The model radial volume density on nonnegative radii below the cutoff. -/
def wValue : radialFunctionType := fun K N r => SValue K N r ^ (N - 1)

/-- The cumulative model radial volume for nonnegative radii below the cutoff. -/
def VValue : radialFunctionType := fun K N r => ∫ u in (0 : ℝ)..r, wValue K N u

end Specs.Geo05.MDistortion
