import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MellinInterior
import Mathlib.Analysis.Meromorphic.Order

open MeasureTheory Set Filter Topology Asymptotics
namespace JointExpansions.AN16.Expected

/-- The tail uses the Lebesgue density x^(c-1). The analytic part after
subtracting the single principal term specifies the residue at each center. -/
def mellinContinuation : Prop :=
  ∀ (n : ℕ) (q : Fin (n+1) → ℝ) (A : Fin (n+1) → ℂ) (b : ℝ) (d : WithTop ℝ)
    (f : ℝ → ℂ), StrictMono q → (∀ i, q i < b) → (↑(-q 0) : WithTop ℝ) < d →
    LocallyIntegrableOn f (Ioi 0) →
    (fun x : ℝ => f x - ∑ i, A i * (x : ℂ) ^ (q i : ℂ)) =O[𝓝[>] 0] (fun x => x ^ b) →
    (∀ c : ℝ, ↑c < d → IntegrableOn (fun x : ℝ => x ^ (c-1) * ‖f x‖) (Ioi 1)) →
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, -q 0 < s.re → ↑s.re < d →
        MellinConvergent f s ∧ F s = mellinTransform f s) ∧
      MeromorphicOn F {s | -b < s.re ∧ ↑s.re < d} ∧
      (∀ s : ℂ, -b < s.re → ↑s.re < d → (∀ i, s ≠ -(q i : ℂ)) → AnalyticAt ℂ F s) ∧
      ∀ i, let p := -(q i : ℂ)
           (∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ ∀ z, F z = H z + A i / (z - p)) ∧
           (A i ≠ 0 → meromorphicOrderAt F p = -1) ∧
           (A i = 0 → AnalyticAt ℂ F p)
end JointExpansions.AN16.Expected
