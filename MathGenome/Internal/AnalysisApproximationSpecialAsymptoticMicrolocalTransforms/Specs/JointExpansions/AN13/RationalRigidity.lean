import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import Mathlib.Topology.ContinuousMap.Compact

namespace JointExpansions.AN13.Expected

def rationalRigidity : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} {f r : C(Set.Icc a b, ℝ)},
    r ∈ rationalClass a b m n → 0 < ‖f - r‖ →
    ∀ (x : Fin (m + n - rationalDefect m n r + 2) → Set.Icc a b),
    StrictMono x → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    (∀ j, (f - r) (x j) = ε * (-1 : ℝ) ^ j.val * ‖f - r‖) →
    ∀ g ∈ rationalClass a b m n, ‖f - g‖ ≤ ‖f - r‖ → g = r

end JointExpansions.AN13.Expected
