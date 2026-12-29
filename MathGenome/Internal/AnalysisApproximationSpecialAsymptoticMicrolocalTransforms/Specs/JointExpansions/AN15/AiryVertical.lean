import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryIntegral
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory Complex Filter
open scoped Topology
namespace JointExpansions.AN15.Airy

def verticalMoment (a : ℂ) (k : ℕ) (s : ℝ) : ℂ :=
  (-(a + s * I)) ^ k * exp (-a * (s : ℂ)^2 - I * (s : ℂ)^3 / 3)

def horizontalJoin (z : ℂ) (k : ℕ) (b R : ℝ) : ℂ :=
  ∫ x in z.sqrt.re..R / Real.sqrt 3,
    (-((x : ℂ) + ↑(b * R) * I)) ^ k * kernel (x + ↑(b * R) * I) z

namespace Expected

def horizontalJoin_tendsto : Prop :=
  ∀ z : ℂ, z ∈ slitPlane → ∀ k : ℕ, k ≤ 1 → ∀ b : ℝ, b = 1 ∨ b = -1 →
    Tendsto (horizontalJoin z k b) atTop (𝓝 0)

def verticalMoment_integrable : Prop :=
  ∀ a : ℂ, 0 < a.re → ∀ k : ℕ, k ≤ 1 → Integrable (verticalMoment a k)

def Ai_vertical : Prop :=
  ∀ z : ℂ, z ∈ slitPlane → ∀ k : ℕ, k ≤ 1 →
    iteratedDeriv k Ai z = exp (-2 * z.sqrt ^ 3 / 3) / (2 * Real.pi) *
      ∫ s : ℝ, verticalMoment z.sqrt k s

end Expected
end JointExpansions.AN15.Airy
