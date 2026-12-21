import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

open scoped ENNReal Interval Nat

namespace Specs.GeoEleven.C02.OperatorD

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The entire operator series used in the left-trivialized derivative of the exponential. -/
noncomputable def value (A : E →L[ℝ] E) : E →L[ℝ] E :=
  ∑' n : ℕ, ((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n

/-- The multilinear coefficients, with the sign included in the scalar coefficient. -/
noncomputable def series (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    FormalMultilinearSeries ℝ (E →L[ℝ] E) (E →L[ℝ] E) :=
  FormalMultilinearSeries.ofScalars (E →L[ℝ] E)
    fun n => (-1 : ℝ) ^ n * ((↑((n + 1)!) : ℝ)⁻¹)

def valueType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (E →L[ℝ] E) → (E →L[ℝ] E)

def absoluteType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E →L[ℝ] E),
    Summable fun n : ℕ => ‖((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n‖

def uniformType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (R : ℝ),
    HasSumUniformlyOn
      (fun (n : ℕ) (A : E →L[ℝ] E) => ((↑((n + 1)!) : ℝ)⁻¹) • (-A) ^ n)
      value (Metric.closedBall 0 R)

def entireType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    HasFPowerSeriesOnBall value (series E) 0 ∞

def integralType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (Y : E),
    value A Y = ∫ t in (0 : ℝ)..1, (NormedSpace.exp ((-t) • A)) Y

def intertwinesType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →L[ℝ] E) (B : F →L[ℝ] F) (L : E →ₗ[ℝ] F),
    (∀ Y, L (A Y) = B (L Y)) → ∀ Y, L (value A Y) = value B (L Y)

end Specs.GeoEleven.C02.OperatorD
