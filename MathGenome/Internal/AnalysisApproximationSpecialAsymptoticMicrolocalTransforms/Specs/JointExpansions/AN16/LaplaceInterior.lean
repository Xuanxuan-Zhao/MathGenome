import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.EReal.Basic

open MeasureTheory Set
noncomputable section
namespace JointExpansions.AN16

def laplaceAbscissa (f : ℝ → ℂ) : EReal :=
  sInf ((fun c : ℝ => (c : EReal)) '' {c | Integrable (laplaceWeight c f) halfLine})

namespace Expected
def laplaceAbscissaType := (ℝ → ℂ) → EReal

def laplaceRight : Prop := ∀ (f : ℝ → ℂ), AEStronglyMeasurable f halfLine →
  ∀ a b : ℝ, a ≤ b → Integrable (laplaceWeight a f) halfLine →
    Integrable (laplaceWeight b f) halfLine

def laplaceInterior : Prop := ∀ (f : ℝ → ℂ), AEStronglyMeasurable f halfLine →
  IntegrableOn f (Ioo 0 1) →
  (∀ c : ℝ, laplaceAbscissa f < c → Integrable (laplaceWeight c f) halfLine) ∧
  (∀ c : ℝ, (c : EReal) < laplaceAbscissa f → ¬ Integrable (laplaceWeight c f) halfLine) ∧
  DifferentiableOn ℂ (laplace f) {s | laplaceAbscissa f < s.re} ∧
  ∀ (k : ℕ) (s : ℂ), laplaceAbscissa f < s.re →
    Integrable (fun t : ℝ => (t : ℂ)^k * Complex.exp (-s*t) * f t) halfLine ∧
    iteratedDeriv k (laplace f) s =
      (-1 : ℂ)^k * ∫ t : ℝ, (t : ℂ)^k * Complex.exp (-s*t) * f t ∂halfLine
end Expected
end JointExpansions.AN16
