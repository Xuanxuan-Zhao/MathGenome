import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.MeasureTheory.Integral.TorusIntegral

noncomputable section
open Complex Real
namespace FourVolumes.AN05

/-- Integrate in coordinate order, with coordinate zero outermost. -/
def orderedCircleIntegral : {n : ℕ} → Cn n → (Fin n → ℝ) → (Cn n → ℂ) → ℂ
  | 0, a, _, g => g a
  | n+1, a, r, g => ∮ w in C(a 0, r 0),
      orderedCircleIntegral (n := n) (a ∘ Fin.succ) (r ∘ Fin.succ)
        (fun y => g (Fin.cons w y))

def cauchyIntegrand {n : ℕ} (f : Cn n → ℂ) (z w : Cn n) : ℂ :=
  f w / ∏ j, (w j - z j)

namespace Expected
def productCauchyKernel : Prop :=
  ∀ {n : ℕ} {a : Cn n} {r : Polyradius n} {U : Set (Cn n)} {f : Cn n → ℂ}
    {z : Cn n}, closedPolydisc a r ⊆ U → ContinuousOn f U →
    SeparatelyHolomorphicOn f U → z ∈ polydisc a r →
    f z = 1 / (2 * π * I : ℂ)^n * orderedCircleIntegral a r.val (cauchyIntegrand f z) ∧
    orderedCircleIntegral a r.val (cauchyIntegrand f z) =
      torusIntegral (cauchyIntegrand f z) a r.val
end Expected
end FourVolumes.AN05
