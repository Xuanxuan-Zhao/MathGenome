import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

noncomputable section
open Complex (I)
namespace JointExpansions.AN15

def besselTerm (n k : ℕ) (w : ℂ) : ℂ :=
  (-1 : ℂ)^k * (w / 2)^(n + 2*k) / (k.factorial * ((n+k).factorial : ℂ))

def besselJ (n : ℕ) (w : ℂ) : ℂ := ∑' k, besselTerm n k w

namespace Specs

def uniform : Prop := ∀ (n : ℕ) (R : ℝ),
  HasSumUniformlyOn (besselTerm n) (besselJ n) {w : ℂ | ‖w‖ ≤ R}

def circle : Prop := ∀ (n : ℕ) (w : ℂ),
  besselJ n w = (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ in -Real.pi..Real.pi, Complex.exp (I * (n * (t : ℂ) - w * Real.sin t))

def cosine : Prop := ∀ x : ℝ,
  besselJ 0 x = (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t : ℝ in -Real.pi..Real.pi, Complex.exp (I * x * Real.cos t)

end Specs
end JointExpansions.AN15
