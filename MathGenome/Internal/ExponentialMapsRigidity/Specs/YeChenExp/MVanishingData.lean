import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CWidthDef

open Filter
open scoped Topology

namespace Specs.YeChenExp.MVanishingData

abbrev RelativeOrbitHistory_type :=
  ℂ → (ℂ → ℂ) → Set ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) →
    (ℕ → ℂ) → (ℕ → ℕ) → ℂ → Prop

/-- The common hypotheses for the relative-coordinate histories of Section 15.
At index `n` the source is `x n`, and the point at lag `i` is
`CPuzzleDef.lagPoint c (x n) (q n) i`. -/
def RelativeOrbitHistory : RelativeOrbitHistory_type :=
  fun c μ Γ U r x q ζ =>
    MRegime.MRegime c μ ∧ CPuzzleDef.PuzzleBoundary c Γ ∧ Scales.IsScale U r ∧ ζ ≠ 0 ∧
    (∀ᶠ n in Limits.freeFilter U, 1 ≤ q n) ∧
    Tendsto (fun n => CPuzzleDef.lagPoint c (x n) (q n) 0 / (r n : ℂ))
      (Limits.freeFilter U) (𝓝 ζ) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n in Limits.freeFilter U,
      ∀ i : ℕ, 1 ≤ i → i < q n → c₁ * r n ≤ ‖CPuzzleDef.lagPoint c (x n) (q n) i‖) ∧
    q ∈ Scales.effectiveTimes c U r

abbrev VanishingWidthHistory_type :=
  ℂ → (ℂ → ℂ) → Set ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℕ →
    (ℕ → ℂ) → (ℕ → ℕ) → ℂ → Prop

/-- The hypotheses of (15.1) at the fixed base depth `m`. At the source lag
`q n` the relative width uses only heights at strictly earlier lags. -/
def VanishingWidthHistory : VanishingWidthHistory_type :=
  fun c μ Γ U r m x q ζ =>
    RelativeOrbitHistory c μ Γ U r x q ζ ∧
    Tendsto (fun n => CWidthDef.relativeWidth c Γ (x n) (q n) m (q n))
      (Limits.freeFilter U) (𝓝 0)

def eventually_central_admissible_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    RelativeOrbitHistory c μ Γ U r x q ζ →
    ∀ᶠ n in Limits.freeFilter U,
      CPuzzleDef.lagPoint c (x n) (q n) 0 ∈ CPuzzleDef.centralPiece c Γ m ∧
      CPuzzleDef.PuzzleAdmissible c Γ (x n) (q n) m

end Specs.YeChenExp.MVanishingData
