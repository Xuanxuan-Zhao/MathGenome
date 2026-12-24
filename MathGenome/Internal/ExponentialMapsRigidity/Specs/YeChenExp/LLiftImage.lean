import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M131
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegularBoundary

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.LLiftImage

open Base CPuzzleDef Limits M131 MRegime MRegular MSingularSet Scales

/-- The lift image inclusion (16.3), with domains that eventually contain
each compact subset of the fixed limiting domain. -/
def liftImage_regular_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ)
    (O : ℕ → Set ℂ) (V : Set ℂ) (J : ℕ → ℂ → ℂ) (m : ℕ → ℕ) (B₀ : ℂ → ℂ),
    let l := freeFilter U
    let x := fun n => J n 1
    let B := fun n z => (Exp.f c)^[m n] (J n z) / (r n : ℂ)
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    D12Complex.IsDomain V → (1 : ℂ) ∈ V →
    (∃ R : ℝ, ∀ᶠ n in l, ‖x n‖ ≤ R) →
    (∀ n, ‖μ (x n)‖ = 1) → UniformDiskError μ x →
    (∀ᶠ n in l, 1 ≤ m n ∧ UnivalentOn (O n) (J n) ∧ UnivalentOn (O n) (B n)) →
    CompactConvergesOn l O V B B₀ →
    (∃ v ∈ V, ∃ w ∈ V, B₀ v ≠ B₀ w) →
    B₀ '' V ⊆ regularLocus U r μ ∧ regularLocus U r μ ⊆ (closedSingularSet c U r)ᶜ

end Specs.YeChenExp.LLiftImage
