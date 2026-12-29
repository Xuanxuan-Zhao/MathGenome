import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_HAAR

namespace JointExpansions.AN13.Expected

def strong_uniqueness : Prop :=
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V] {d : ℕ},
    1 ≤ d → ↑d ≤ (Set.univ : Set K).encard → Module.finrank ℝ V = d →
    IsHaar V d → ∀ f v : C(K, ℝ), Specs.JointExpansions.AN13.IsBest f V v →
    ∃ γ : ℝ, 0 < γ ∧
      (∀ h ∈ V, ‖f - v‖ + γ * ‖h‖ ≤ ‖f - v - h‖) ∧
      (∀ g w : C(K, ℝ), Specs.JointExpansions.AN13.IsBest g V w →
        ‖w - v‖ ≤ 2 * γ⁻¹ * ‖f - g‖)

end JointExpansions.AN13.Expected
