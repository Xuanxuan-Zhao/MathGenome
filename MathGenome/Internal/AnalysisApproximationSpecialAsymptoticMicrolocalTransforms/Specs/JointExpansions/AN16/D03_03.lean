import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LocalizedMask

open JointExpansions.AN19 Filter Topology
namespace JointExpansions.AN16.Visible
open LocalizedMask

def Expected.multiplier : Prop := LocalizedMask.Expected.agreement

def Expected.regularity : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ a : Direction n → ℂ, SmoothMask a →
    ∀ x ξ : E n, ∀ hξ : ξ ≠ 0,
      let w := dir ξ hξ
      let ν : Direction n := ⟨-w.val, by simp⟩
      (0 < ‖a w‖ + ‖a ν‖ →
        ∀ (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u)) (s : ℝ),
          sobolevRegularAt s u (x,ξ) ↔ sobolevRegularAt (s + n - 1) (N a u h) (x,ξ)) ∧
      ((∀ᶠ v in 𝓝 w, a v = 0) → (∀ᶠ v in 𝓝 ν, a v = 0) →
        ∀ (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u)),
          smoothRegularAt (N a u h) (x,ξ))

def Expected.recovery : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ a : Direction n → ℂ, SmoothMask a →
    ∀ x ξ : E n, ∀ hξ : ξ ≠ 0,
      let w := dir ξ hξ
      let ν : Direction n := ⟨-w.val, by simp⟩
      0 < ‖a w‖ + ‖a ν‖ →
        ∃ K : Kernel (n := n) ⊤, IsProperPsi ((n : ℝ) - 1) K ∧
          ∃ B, LocalMapping.DualAction K B ∧
            ∀ (u : DistributionSpace (n := n) ⊤) (h : IsCompact (relativeSupport u)),
              smoothRegularAt (B (N a u h) - u) (x,ξ)

end JointExpansions.AN16.Visible
