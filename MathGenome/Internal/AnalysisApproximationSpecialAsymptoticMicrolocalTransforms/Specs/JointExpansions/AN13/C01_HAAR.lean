import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR_DEFINITION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Extrema
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best

namespace JointExpansions.AN13.Expected

def haar_uniqueness : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] {d : ℕ},
    1 ≤ d → ↑d ≤ (Set.univ : Set K).encard → Module.finrank ℝ V = d →
    ((∀ f : C(K, ℝ), ∃! v, Specs.JointExpansions.AN13.IsBest f V v) ↔ IsHaar V d)

/-- Applies to every positive residual e = f - v and every choice of certificate. -/
def haar_certificate_size : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] {d : ℕ},
    1 ≤ d → ↑d ≤ (Set.univ : Set K).encard → Module.finrank ℝ V = d →
    IsHaar V d → ∀ (e : C(K, ℝ)), 0 < ‖e‖ →
    ∀ {s : ℕ} (x : Fin s → K) (w : Fin s → ℝ),
      s ≤ d + 1 → Function.Injective x → (∀ j, x j ∈ activeSet e) →
      (∀ j, 0 < w j) → (∑ j, w j) = 1 →
      (∀ h ∈ V, (∑ j, w j * activeSign e (x j) * h (x j)) = 0) →
      s = d + 1

end JointExpansions.AN13.Expected
