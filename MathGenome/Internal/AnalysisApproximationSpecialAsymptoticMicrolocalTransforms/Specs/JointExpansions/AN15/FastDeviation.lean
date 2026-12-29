import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ODEData
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace JointExpansions.AN15.Fast

open Set
universe u

def region {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (m : E → ℝ) (R e₀ : ℝ) : Set (E × ℝ × ℝ) :=
  {p | p.1 ∈ K ∧ |p.2.1 - m p.1| ≤ R ∧ p.2.2 ∈ Icc 0 e₀}

def estimate : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E × ℝ × ℝ → E) (g : E × ℝ × ℝ → ℝ) (m : E → ℝ) (X : ℝ → E)
    (T ρ R e₀ c : ℝ), 0 ≤ T → 0 < ρ → 0 < R → 0 < e₀ → 0 < c →
    ContinuousOn X (Icc 0 T) →
    let K := (fun p : ℝ × E => X p.1 + p.2) '' (Icc 0 T ×ˢ Metric.closedBall 0 ρ)
    let D := region K m R e₀
    (∀ x ∈ K, ContDiffAt ℝ 1 m x) →
    (∀ x ∈ K, g (x, m x, 0) = 0) →
    (∀ p ∈ D, ContDiffAt ℝ 1 f p) →
    (∀ p ∈ D, ContDiffAt ℝ 1 g p) →
    (∀ p ∈ D, fderiv ℝ g p (0, 1, 0) ≤ -c) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
      ∀ b ∈ Icc 0 T, ∀ (x : ℝ → E) (y : ℝ → ℝ),
      ODE.C1OnInterval 0 b x (fun s => f (x s, y s, e)) →
      ODE.C1OnInterval 0 b y (fun s => g (x s, y s, e) / e) →
      ODE.uniformErrorLE 0 b x X ρ →
      let z := fun s => y s - m (x s)
      (∀ s ∈ Icc 0 b, |z s| ≤ R) →
      ∀ t ∈ Icc 0 b,
        |z t| ≤ |z 0| * Real.exp (-c * t / e) + B / c * e * (1 - Real.exp (-c * t / e)) ∧
        (∫ s in (0 : ℝ)..t, |z s|) ≤ e * (|z 0| + B * T) / c

end JointExpansions.AN15.Fast
