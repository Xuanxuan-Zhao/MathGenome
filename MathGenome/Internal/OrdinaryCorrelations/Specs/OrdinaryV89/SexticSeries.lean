import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Trunc

/-! The formal series conventions of Appendix B, paper.tex 6023–6031 and 6054–6075. -/

namespace OrdinaryV89.SexticSeriesSpec

noncomputable section

def truncationType := ℕ → PowerSeries ℂ → Polynomial ℂ

/-- Keep the coefficients in degrees strictly below the cutoff. -/
def truncLt : truncationType := fun d A => PowerSeries.trunc d A

/-- Keep the coefficients through the specified degree, including that degree. -/
def truncLe : truncationType := fun d A => PowerSeries.trunc (d + 1) A

def coeffNormType := ℝ → PowerSeries ℂ → ℝ

/-- Weighted coefficient sum at radius `t`. Use polynomial coercion for polynomial inputs.
For a finite coefficient norm on a series, require `HasFiniteCoeffNorm t A`. -/
def coeffNorm : coeffNormType :=
  fun t A => ∑' j : ℕ, ‖PowerSeries.coeff j A‖ * t ^ j

def finiteCoeffNormType := ℝ → PowerSeries ℂ → Prop

/-- The radius is positive and the weighted absolute coefficient sum converges. -/
def HasFiniteCoeffNorm : finiteCoeffNormType :=
  fun t A => 0 < t ∧ Summable (fun j : ℕ => ‖PowerSeries.coeff j A‖ * t ^ j)

/-- The formal logarithm is taken at a series with constant term one. -/
def formalLogType := (A : PowerSeries ℂ) → PowerSeries.constantCoeff A = 1 → PowerSeries ℂ

def formalLog : formalLogType := fun A _ => PowerSeries.logOf A

def characterSeriesType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → PowerSeries ℂ

/-- The coefficient of degree `k` in `A_η`. The index `n + 1` ranges over positive
integers, and the natural power of the logarithm includes `0 ^ 0 = 1`. -/
def characterSeries : characterSeriesType :=
  fun {q} _ η v => PowerSeries.mk fun k =>
    (∑' n : ℕ,
      let l := n + 1
      η (l : ZMod q) * Complex.exp ((v : ℂ) * Complex.I * (Real.log (l : ℝ) : ℂ)) *
        (Real.log (l : ℝ) : ℂ) ^ k / (l : ℂ) ^ 2) / (k.factorial : ℂ)

end

end OrdinaryV89.SexticSeriesSpec
