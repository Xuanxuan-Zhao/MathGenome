import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis Filter

namespace Specs.FourVolumes.AN01

def realPowerSeriesHasSum_iff : Prop :=
  ∀ (a : ℕ → ℝ) (c x S : ℝ), RealPowerSeriesHasSum a c x S ↔
    RealSeriesHasSum (fun n => a n * (x - c)^n) S

def realPowerSeriesRadius_eq : Prop :=
  ∀ a : ℕ → ℝ, realPowerSeriesRadius a =
    (limsup (fun n : ℕ => ENNReal.ofReal (nonnegativeRoot (n + 1) |a (n + 1)|)) atTop)⁻¹

def realFormalDerivativeTerm_eq : Prop :=
  ∀ (a : ℕ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) (n : ℕ),
    realFormalDerivativeTerm a c k x n = iteratedDeriv k (fun y => a n * (y - c)^n) x

def realFormalDerivativeTerm_zero_of_lt : Prop :=
  ∀ (a : ℕ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) (n : ℕ), n < k →
    realFormalDerivativeTerm a c k x n = 0

def realDerivativeCoefficientsType := (ℕ → ℝ) → ℕ → ℝ

noncomputable def realDerivativeCoefficientsValue : realDerivativeCoefficientsType :=
  fun a n => (n + 1 : ℝ) * a (n + 1)

def realFormalDerivativeTerm_shift : Prop :=
  ∀ (a : ℕ → ℝ) (c x : ℝ) (n : ℕ), realFormalDerivativeTerm a c 1 x (n + 1) =
    realPowerSeriesTerm (realDerivativeCoefficientsValue a) c x n

def realPrimitiveCoefficients_zero : Prop :=
  ∀ a : ℕ → ℝ, realPrimitiveCoefficients a 0 = 0

def realPrimitiveCoefficients_succ : Prop :=
  ∀ (a : ℕ → ℝ) (n : ℕ), realPrimitiveCoefficients a (n + 1) = a n / (n + 1 : ℝ)

end Specs.FourVolumes.AN01
