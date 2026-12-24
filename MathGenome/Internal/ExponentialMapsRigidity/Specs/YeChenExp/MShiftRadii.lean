import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThirds

noncomputable section

open Filter
open scoped Topology

namespace Specs.YeChenExp.MShiftRadii

open CPuzzleDef CHeightDef CWidthDef CEnergyDef

/-- The shallower piece at the same mark `y_j` is taken at depth `m + j - T`.
The depth formula is used on the interval `a + T ≤ j ≤ b`. -/
def shifted_radius_estimate_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ)
    (a b T l h : ℕ → ℕ),
    MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    let F := Limits.freeFilter U
    let E := fun n => intervalEnergy c Γ (x n) (q n) m
    (∀ᶠ n in F,
      1 ≤ a n ∧ 1 ≤ T n ∧ a n + T n ≤ l n ∧ l n ≤ h n ∧ h n ≤ b n ∧
      b n < q n ∧ relativeWidth c Γ (x n) (q n) m (a n) ≤ 1) →
    Tendsto (fun n => E n (a n + T n) (l n - 1 - T n)) F atTop →
    ∃ M k : ℝ, 0 < M ∧ 0 < k ∧
      let V := fun n j => puzzlePiece c Γ (m + (j - T n)) (lagPoint c (x n) (q n) j)
      let d := fun n j => lagRadius c Γ (x n) (q n) m j /
        Geometry.conformalRadius (V n j) (lagPoint c (x n) (q n) j)
      let δ := fun n => Real.exp (-k * E n (a n + T n) (l n - 1))
      (∀ᶠ n in F,
        (∀ j, a n + T n ≤ j → j ≤ b n →
          PuzzlePieceDefined c Γ (m + (j - T n)) (lagPoint c (x n) (q n) j) ∧
          lagPiece c Γ (x n) (q n) m j ⊆ V n j ∧
          (Geometry.green (V n j) 0 (lagPoint c (x n) (q n) j)).toReal ≤ M) ∧
        ∀ j, l n ≤ j → j ≤ h n → 0 ≤ 1 - d n j ∧ 1 - d n j ≤ δ n) ∧
      Tendsto δ F (𝓝 0)

end Specs.YeChenExp.MShiftRadii
