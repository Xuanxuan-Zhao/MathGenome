import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter
open scoped Topology

namespace ShiftLimits.ResidueTwistSpec

noncomputable section

def phase (t x : ℝ) : ℂ := Circle.exp (t * Real.log x)

def denominator (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I

def twistedCharacter {d : ℕ} (χ : DirichletCharacter ℂ d) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod d) * Phase.toArithmeticSequence (Phase.twist t) n

def residueLimit : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (a : ZMod d) (t : ℝ),
    Tendsto (fun N : ℕ ↦ Phase.mean N fun n ↦
      if (n : ZMod d) = a then phase t ((n : ℝ) / N) else 0)
      atTop (𝓝 (1 / ((d : ℂ) * denominator t)))

def uniformLaw : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f →
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) / N)) / (N : ℝ))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x))

def shiftedMeanError : Prop :=
  ∀ (t : ℝ) (h : ℤ), Tendsto
    (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N,
        ‖(Phase.twist t).zeroExtend ((n : ℤ) + h) -
          (Phase.twist t).toArithmeticSequence n‖) / (N : ℝ))
    atTop (𝓝 0)

/-- The rescaled sample has vanishing mean shift error, with arithmetic
zero extension at nonpositive arguments. -/
def normalizedShiftMeanError : Prop :=
  ∀ (t : ℝ) (h : ℤ), Tendsto
    (fun N : ℕ ↦
      (∑ n ∈ Finset.Icc 1 N,
        ‖(if 0 < (n : ℤ) + h then phase t (((n : ℝ) + (h : ℝ)) / N) else 0) -
          phase t ((n : ℝ) / N)‖) / (N : ℝ))
    atTop (𝓝 0)

def adjacentRatio : Prop :=
  ∀ t : ℝ, Tendsto (fun n : ℕ ↦
    (Phase.twist t).toArithmeticSequence n *
      star ((Phase.twist t).toArithmeticSequence (n + 1))) atTop (𝓝 1)

def tripleMean : Prop :=
  ∀ t : ℝ,
    let b := (Phase.twist t).toArithmeticSequence
    let m := fun N ↦ Phase.mean N (fun n ↦ b n * b (n + 1) * b (n + 2))
    Tendsto (fun N ↦ m N - (Phase.twist (3 * t)).toArithmeticSequence N /
      denominator (3 * t)) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ‖m N‖) atTop (𝓝 (‖denominator (3 * t)‖⁻¹)) ∧
    0 < ‖denominator (3 * t)‖⁻¹

def conjugateMean : Prop :=
  ∀ t : ℝ, Tendsto (fun N : ℕ ↦ Phase.mean N fun n ↦
    (Phase.twist t).toArithmeticSequence n *
      star ((Phase.twist t).toArithmeticSequence (n + 1))) atTop (𝓝 1)

def characterShiftMean : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (χ : DirichletCharacter ℂ d) (t : ℝ),
    Tendsto (fun N : ℕ ↦ Phase.mean N fun n ↦
      twistedCharacter χ t n * star (twistedCharacter χ t (n + d)))
      atTop (𝓝 ((d.totient : ℂ) / d))

def characterTestMean : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (χ : DirichletCharacter ℂ d) (t : ℝ),
    Tendsto (fun N : ℕ ↦ (Phase.mean N fun n ↦
      twistedCharacter χ t n * star (χ (n : ZMod d))) -
      ((d.totient : ℂ) / d) * (Phase.twist t).toArithmeticSequence N / denominator t)
      atTop (𝓝 0)

end

end ShiftLimits.ResidueTwistSpec
