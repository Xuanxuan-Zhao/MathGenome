import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open scoped Real
namespace JointExpansions.AN15.Airy.Green

def m (s : ℝ) := (1 + |s|) ^ (-(1/4) : ℝ)
def n (s : ℝ) := (1 + |s|) ^ (1/4 : ℝ)
def E (s : ℝ) := Real.exp (2 * (max s 0) ^ (3/2 : ℝ) / 3)
def K (s t : ℝ) := π * (BiReal s * AiReal t - AiReal s * BiReal t)
def Ks (s t : ℝ) := π * (deriv BiReal s * AiReal t - deriv AiReal s * BiReal t)

namespace Expected

def identities : Prop :=
  (∀ t, K t t = 0 ∧ Ks t t = 1) ∧
  ∀ s t, HasDerivAt (fun x => K x t) (Ks s t) s ∧
    HasDerivAt (fun x => Ks x t) (s * K s t) s

def estimates : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s t : ℝ,
    (s ≤ t → |K s t| * (m t / E t) ≤ C * (m s / E s) * m t ^ 2 ∧
      |Ks s t| * (m t / E t) ≤ C * (n s / E s) * m t ^ 2) ∧
    (t ≤ s → |K s t| * (m t * E t) ≤ C * (m s * E s) * m t ^ 2 ∧
      |Ks s t| * (m t * E t) ≤ C * (n s * E s) * m t ^ 2)

def mass : Prop :=
  ∀ L U : ℝ, L < 0 → 0 < U → ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h →
    |∫ t in L * h ^ (-(2/3) : ℝ)..U * h ^ (-(2/3) : ℝ), m t ^ 2| ≤
      C * h ^ (-(1/3) : ℝ)

end Expected
end JointExpansions.AN15.Airy.Green
