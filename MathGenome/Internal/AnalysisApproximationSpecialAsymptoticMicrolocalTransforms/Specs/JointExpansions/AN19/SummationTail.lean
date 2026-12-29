import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_01

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19

def cutTerm {n : ℕ} (χ : E n → ℂ) (R : ℝ) (a : Sym n) : Sym n :=
  fun z => χ (R⁻¹ • z.2) * a z

def Expected.summationTail : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : ℕ → Sym n}
    {K : ℕ → Set (E n)} {χ : E n → ℂ},
    (∀ j : ℕ, 0 < j → IsSymbol U (m - j) (a j)) →
    (∀ j, K j ⊆ U) → (∀ j, IsCompact (K j)) →
    (∀ L ⊆ U, IsCompact L → ∀ᶠ j in atTop, L ⊆ K j) →
    ContDiff ℝ ∞ χ → (∀ ξ, ‖ξ‖ ≤ 1 → χ ξ = 0) → (∀ ξ, 2 ≤ ‖ξ‖ → χ ξ = 1) →
    ∃ R : ℕ → ℝ, (∀ j, 2 ^ j ≤ R j) ∧
      (∀ j : ℕ, 0 < j → ∀ α β : MI n, (∑ i, α i) + (∑ i, β i) ≤ j →
        ∀ x ∈ K j, ∀ ξ, ‖mixed α β (cutTerm χ (R j) (a j)) (x,ξ)‖ ≤
          (2 ^ j : ℝ)⁻¹ * rho ξ ^ (m - j + 1 - (∑ i, β i : ℕ))) ∧
      LocallyFinite (fun j => Function.support (fun ξ : E n => χ ((R j)⁻¹ • ξ))) ∧
      ∀ N : ℕ, IsSymbol U (m - N)
        (fun z => ∑' j : ℕ, if N < j then cutTerm χ (R j) (a j) z else 0)

end JointExpansions.AN19
