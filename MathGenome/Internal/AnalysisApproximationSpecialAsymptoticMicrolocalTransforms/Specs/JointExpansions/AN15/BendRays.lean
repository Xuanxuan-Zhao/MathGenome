import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
namespace JointExpansions.AN15.Airy

/-- Both rays are parametrized outwards. -/
def bendPair (s : ℝ) (u : ℂ) : Prop :=
  (s = 1 ∧ u = uPlus) ∨ (s = -1 ∧ u = uMinus)

/-- Travel from the imaginary axis to the defining ray. -/
def bendPoint (s R t : ℝ) : ℂ :=
  R * exp (((s * (Real.pi / 2 - t) : ℝ) : ℂ) * I)

def bendDensity (s R x : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (-s * I * bendPoint s R t) * (-bendPoint s R t)^k * kernel (bendPoint s R t) x

def bendArc (s R x : ℝ) (k : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi / 6, bendDensity s R x k t

namespace Expected

def bend_phase : Prop :=
  ∀ x : ℝ, ∀ᶠ R : ℝ in atTop, ∀ s : ℝ, s = 1 ∨ s = -1 →
    ∀ t ∈ Icc 0 (Real.pi / 6),
    ((bendPoint s R t)^3 / 3 - x * bendPoint s R t).re ≤ -(R^3 / Real.pi) * t

def bend_estimate : Prop :=
  ∀ (x : ℝ) (k : ℕ), k ≤ 1 → ∀ᶠ R : ℝ in atTop,
    ∀ s : ℝ, s = 1 ∨ s = -1 → ‖bendArc s R x k‖ ≤ Real.pi * R^k / R^2

def bend_identity : Prop :=
  ∀ (s : ℝ) (u : ℂ), bendPair s u → ∀ (x : ℝ) (k : ℕ) (R : ℝ),
    (∫ r in (0 : ℝ)..R, rayMoment u k x r) =
      (∫ r in (0 : ℝ)..R, rayMoment (s * I) k x r) + bendArc s R x k

def bend_limit : Prop :=
  ∀ (s : ℝ) (u : ℂ), bendPair s u → ∀ (x : ℝ) (k : ℕ), k ≤ 1 →
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, rayMoment (s * I) k x r)
      atTop (𝓝 (∫ r : ℝ in Ioi 0, rayMoment u k x r))

end Expected
end JointExpansions.AN15.Airy
