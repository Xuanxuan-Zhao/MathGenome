import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Topology.ContinuousMap.Compact

namespace JointExpansions.AN13.Expected

/-- Opposite signs on each consecutive pair, with either initial sign allowed. -/
def rationalLower : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ {m n : ℕ} (f r : C(Set.Icc a b, ℝ)),
    r ∈ rationalClass a b m n → ∀ {η : ℝ}, 0 < η →
    ∀ x : Fin (m + n - rationalDefect m n r + 2) → Set.Icc a b,
    StrictMono x →
    (∀ i, η ≤ |f (x i) - r (x i)|) →
    (∀ i : Fin (m + n - rationalDefect m n r + 1),
      (f (x i.castSucc) - r (x i.castSucc)) * (f (x i.succ) - r (x i.succ)) < 0) →
    η ≤ Metric.infDist f (rationalClass a b m n)

end JointExpansions.AN13.Expected
